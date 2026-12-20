// The Makefile of sail-arm replaces some functions of the model when it
// generates the IR, with versions for the symbolic execution in Isla. Among
// other things they don't reset the registers. Pydrofoil uses this empty file
// instead, to keep the original functions.
