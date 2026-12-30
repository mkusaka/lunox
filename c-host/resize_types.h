typedef struct {
    void *data;
    size_t bytes;
} Capacity;

typedef struct Identity {
    struct Identity *next;
    int64_t id;
} Identity;

typedef struct {
    Identity identity;
    Capacity capacity[2];  /* hash nodes, then split array */
} ObjectAddress;
