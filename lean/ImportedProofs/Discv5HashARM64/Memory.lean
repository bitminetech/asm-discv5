import ImportedProofs.Discv5HashARM64.Prefix

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords writeWords_outside
  writeWords_canRead writeWords_canWrite)

def localRegion (s : State) : Region := ⟨stackInputAddress s, 328⟩
def savedRegion (s : State) : Region := ⟨savedArea s, 96⟩
def headerRegion (s : State) : Region := ⟨stackInputAddress s, 24⟩

def headerWord (count : Address) (i : Nat) : Address :=
  if i = 0 then 328#64 else if i = 1 then 24#64 else count

theorem header_memory (s : State) :
    inputHeader s = writeWords s.mem s.sp (headerWord (s.readReg64 .x1)) 3 := by
  simp (config := {decide := true}) [inputHeader, writeWords, headerWord]

theorem copyArguments_memory (s : State) :
    (copyArguments s).mem =
      writeWords (frameMem s 96#64) (stackInputAddress s) (headerWord (s.readReg64 .x1)) 3 := by
  change inputHeader (beforeHeader s) = _
  rw [header_memory]
  rfl

theorem prefix_exterior {s : State} (entry : StackEntry s) {p : Address}
    (outside : ¬ (stackOwned s).Contains p) : (copyArguments s).mem.cells p = s.mem.cells p := by
  have header := stack_spot entry 432 24 (by decide) (by decide)
  have save := stack_spot entry 96 96 (by decide) (by decide)
  have outHeader := caller_outside_delta (headerRegion s) header.1 p (fun inside => outside (header.2 p inside))
  have outSaved := caller_outside_delta (savedRegion s) save.1 p (fun inside => outside (save.2 p inside))
  rw [copyArguments_memory]
  exact (writeWords_outside _ _ _ _ p outHeader).trans (writeWords_outside _ _ _ _ p outSaved)

theorem copyArguments_readable {s : State} {p : Address} {n : Nat} (grant : s.mem.canRead p n = true) :
    (copyArguments s).mem.canRead p n = true := by
  rw [copyArguments_memory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ grant)

theorem copyArguments_writable {s : State} {p : Address} {n : Nat} (grant : s.mem.canWrite p n = true) :
    (copyArguments s).mem.canWrite p n = true := by
  rw [copyArguments_memory, writeWords_canWrite, frameMem, writeWords_canWrite]
  exact grant

end Discv5.Hash.ARM64
