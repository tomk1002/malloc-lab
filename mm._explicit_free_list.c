/*
 * mm.c - A simple implicit free list allocator
 * using next-fit search and immediate coalescing.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>
#include <limits.h>  // for SIZE_MAX
#include <stdint.h>


#include "mm.h"
#include "memlib.h"

/* alignment */
#define ALIGNMENT 8
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

/* Basic constants and macros */
#define WSIZE       4               /* Word and header/footer size (bytes) */
#define DSIZE       8               /* Double word size (bytes) */
#define CHUNKSIZE   (1 << 12)       /* Extend heap by this amount (bytes) */

#define MAX(x, y) ((x) > (y) ? (x) : (y))

/* Pack a size and allocated bit into a word */
#define PACK(size, alloc)  ((size) | (alloc))

/* Read and write a word at address p */
#define GET(p)       (*(unsigned int *)(p))
#define PUT(p, val)  (*(unsigned int *)(p) = (val))

/* Read the size and allocated fields from address p */
#define GET_SIZE(p)  (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

/* Given block ptr bp, compute address of its header and footer */
#define HDRP(bp)       ((char *)(bp) - WSIZE)
#define FTRP(bp)       ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

/* Given block ptr bp, compute address of next and previous blocks */
#define NEXT_BLKP(bp)  ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE)))
#define PREV_BLKP(bp)  ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))

/* Private global variables */
static char *heap_listp = 0;   /* pointer to first block */
static char *free_listp = 0;   /* pointer to first FREE block */
/* Function prototypes */
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void list_add(void *bp);
static void list_remove(void *bp);

/* Read/Write pointers for explicit free list */
/* Assumes pointers are 4 bytes (WSIZE) */
#define GET_NEXT_FREE(bp)  (*(char **)(bp))
#define SET_NEXT_FREE(bp, next)  (GET_NEXT_FREE(bp) = (next))

#define GET_PREV_FREE(bp)  (*(char **)((char *)(bp) + WSIZE))
#define SET_PREV_FREE(bp, prev)  (GET_PREV_FREE(bp) = (prev))


team_t team = {"", "", "", "", ""};

/*
 * mm_init - Initialize the heap with a prologue and epilogue block.
 */
int mm_init(void)
{
    if ((heap_listp = mem_sbrk(4 * WSIZE)) == (void *)-1)
        return -1;

    PUT(heap_listp, 0);                             /* Alignment padding */
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1));  /* Prologue header */
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1));  /* Prologue footer */
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));      /* Epilogue header */
    heap_listp += (2 * WSIZE);

    free_listp = NULL; /* Initialize explicit free list */
    /* Extend the empty heap */
    if (extend_heap(CHUNKSIZE / WSIZE) == NULL)
        return -1;

    return 0;
}

/*
 * mm_malloc - Allocate a block of at least size bytes of payload.
 */
void *mm_malloc(size_t size)
{
    size_t asize;      /* Adjusted block size */
    size_t extendsize; /* Amount to extend heap if no fit */
    char *bp;

    if (size == 0)
        return NULL;

    if (size <= DSIZE)
        asize = 2 * DSIZE;
    else
        asize = DSIZE * ((size + (DSIZE) + (DSIZE - 1)) / DSIZE);

    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize);
        return bp;
    }

    extendsize = MAX(asize, CHUNKSIZE);
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL)
        return NULL;
    place(bp, asize);
    return bp;
}

void *mm_realloc(void *ptr, size_t size)
{
   if (ptr == NULL) return mm_malloc(size);
   if (size == 0)   { mm_free(ptr); return NULL; }

   void *newptr = mm_malloc(size);
   if (newptr == NULL) return NULL;

   /* Copy min(old payload, new size) bytes */
   size_t oldsize = GET_SIZE(HDRP(ptr)) - DSIZE; /* payload only */
   size_t copySize = (size < oldsize) ? size : oldsize;
   memcpy(newptr, ptr, copySize);
   mm_free(ptr);
   return newptr;
}


/*
 * mm_free - Free a block and coalesce if possible.
 */
void mm_free(void *bp)
{
    size_t size = GET_SIZE(HDRP(bp));

    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    coalesce(bp);
}

/*
 * coalesce - Merge adjacent free blocks.
 */
static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));

    if (prev_alloc && next_alloc) {                /* Case 1 */
        /* No merge, just add to list */
    } 
    else if (prev_alloc && !next_alloc) {        /* Case 2: merge with next */
        list_remove(NEXT_BLKP(bp)); /* Remove next block from free list */
        
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    } 
    else if (!prev_alloc && next_alloc) {        /* Case 3: merge with prev */
        list_remove(PREV_BLKP(bp)); /* Remove prev block from free list */
        
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    } 
    else {                                       /* Case 4: merge both */
        list_remove(PREV_BLKP(bp)); /* Remove prev block */
        list_remove(NEXT_BLKP(bp)); /* Remove next block */

        size += GET_SIZE(HDRP(PREV_BLKP(bp))) +
                GET_SIZE(FTRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }
    
    /* Add the newly coalesced block to the free list */
    list_add(bp);

    /* last_bp logic REMOVED */

    return bp;
}

/*
 * list_add - Add a free block to the front of the free list (LIFO).
 */
static void list_add(void *bp)
{
    // Set next pointer of new block to old head
    SET_NEXT_FREE(bp, free_listp); 
    
    // Set prev pointer of old head (if it exists) to new block
    if (free_listp != NULL)
        SET_PREV_FREE(free_listp, bp);

    // Set prev pointer of new block to NULL (it's the new head)
    SET_PREV_FREE(bp, NULL); 
    
    // Update head of free list
    free_listp = bp;
}


/*
 * list_add - ADDRESS-BASED
 */
// static void list_add(void *bp)
// {
//     char *current = free_listp;
//     char *prev = NULL;

//     /* * Traverse the free list to find the correct insertion point.
//      * We scan until we find a block 'current' whose address
//      * is greater than the block 'bp' we are adding.
//      */
//     while (current != NULL && current < (char *)bp) {
//         prev = current;
//         current = GET_NEXT_FREE(current);
//     }

//     /*
//      * Now, 'bp' goes between 'prev' and 'current'.
//      *
//      * 4 cases:
//      * 1. List is empty (prev = NULL, current = NULL)
//      * 2. Insert at head (prev = NULL, current != NULL)
//      * 3. Insert at tail (prev != NULL, current = NULL)
//      * 4. Insert in middle (prev != NULL, current != NULL)
//      *
//      * This logic handles all 4 cases.
//      */

//     // Set bp's pointers
//     SET_NEXT_FREE(bp, current);
//     SET_PREV_FREE(bp, prev);

//     // Update prev's next pointer
//     if (prev != NULL) {
//         SET_NEXT_FREE(prev, bp);
//     } else {
//         // Case 1 or 2: 'bp' is the new head of the list
//         free_listp = bp;
//     }

//     // Update current's prev pointer
//     if (current != NULL) {
//         // Case 2 or 4: 'current' is no longer the head
//         SET_PREV_FREE(current, bp);
//     }
    
//     // Case 1 (empty list) or 3 (insert at tail) are also covered,
//     // as 'current' is NULL and this block is skipped.
// }

/*
 * list_remove - Remove a free block from the free list.
 */
static void list_remove(void *bp)
{
    char *prev = GET_PREV_FREE(bp);
    char *next = GET_NEXT_FREE(bp);

    if (prev) {
        // If not head, set prev's next to our next
        SET_NEXT_FREE(prev, next);
    } else {
        // If we are the head, update the global head pointer
        free_listp = next;
    }

    if (next) {
        // If not tail, set next's prev to our prev
        SET_PREV_FREE(next, prev);
    }
}

/*
 * extend_heap - Extend heap by given words and return new block pointer.
 */
static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;

    size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;
    if ((long)(bp = mem_sbrk(size)) == -1)
        return NULL;

    PUT(HDRP(bp), PACK(size, 0));         /* Free block header */
    PUT(FTRP(bp), PACK(size, 0));         /* Free block footer */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1)); /* New epilogue header */

    return coalesce(bp);
}

/*
 * find_fit - Next-fit search for a free block.
 */
static void *find_fit(size_t asize)
{  
    void *bp;

    /* Traverse the free list */
    for (bp = free_listp; bp != NULL; bp = GET_NEXT_FREE(bp)) {
        if (asize <= GET_SIZE(HDRP(bp))) {
            return bp;
        }
    }

    return NULL; /* No fit */
}


/*
 * place - Place a block and split if remainder is large enough.
 */
static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));

    /* Remove the allocated block from the free list */
    list_remove(bp);

    if ((csize - asize) >= (2 * DSIZE)) { 
        /* Split the block */
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));
        
        void *remainder_bp = NEXT_BLKP(bp);
        PUT(HDRP(remainder_bp), PACK(csize - asize, 0));
        PUT(FTRP(remainder_bp), PACK(csize - asize, 0));
        
        /* Add the new free remainder to the free list */
        list_add(remainder_bp); 
    } else {
        /* Don't split, use the whole block */
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

