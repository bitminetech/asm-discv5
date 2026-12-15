import Proofs.Discv5ShellReceiveMacOSArm64InitialDispatch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

namespace Binding

abbrev overlay (edits : ByteEdits) (m : Memory) : Memory := edits.applyTo Memory.write8 m

theorem overlay_append (x y : ByteEdits) (m : Memory) :
    overlay (x ++ y) m = overlay y (overlay x m) := by
  simp only [overlay,ByteEdits.applyTo,List.foldl_append]

theorem edited_memory (s : State) (edits : ByteEdits) :
    (changeBytes edits s).mem = overlay edits s.mem := by
  induction edits generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih (patch s w.1 w.2)

def replyWith (edits : ByteEdits) (r : ServiceReturn) : ServiceReturn :=
  ⟨r.value,overlay edits r.memory⟩

theorem resume_overlay (edits : ByteEdits) (s : State) (abi : ABICompletion) (r : ServiceReturn) :
    resume s abi (replyWith edits r) = changeBytes edits (resume s abi r) := by
  induction edits generalizing r with
  | nil => rfl
  | cons w ws ih => exact ih ⟨r.value,Memory.write8 r.memory w.1 w.2⟩

def stores (p : Address) : List (BitVec 8) → ByteEdits
  | [] => []
  | b :: bs => (p,b) :: stores (p+1) bs

theorem overlay_bytes (p : Address) (bs : List (BitVec 8)) (m : Memory) :
    overlay (stores p bs) m = m.writeBytes p bs := by
  induction bs generalizing m p with
  | nil => rfl
  | cons b bs ih => exact ih (p+1) (m.write8 p b)

def edits64 (p v : Address) := stores p (Discv5.Bucket.ARM64.wordBytes v)

theorem overlay_word (p v : Address) (m : Memory) :
    overlay (edits64 p v) m = m.write64 p v := by
  rw [edits64,overlay_bytes,Discv5.Bucket.ARM64.write64_bytes]

theorem overlay_dword (edits : ByteEdits) (p : Address) (v : BitVec 32) (m : Memory)
    (free : ∀ w ∈ edits, Apart w.1 p 4) :
    (overlay edits m).write32 p v = overlay edits (m.write32 p v) := by
  induction edits generalizing m with
  | nil => rfl
  | cons w ws ih =>
    have step : (m.write8 w.1 w.2).write32 p v = (m.write32 p v).write8 w.1 w.2 := by
      let bytes := (List.range 4).map fun i => v.extractLsb' (8*i) 8
      have arrange (n : Memory) : n.write32 p v = n.writeBytes p bytes := by
        simp [bytes,Memory.write32,Memory.writeBytes,List.range_succ_eq_map,BitVec.add_assoc]
      rw [arrange,arrange]
      apply Discv5.StoreBE.ARM64.writeBytes_commute_patch
      intro i hi
      exact (free w (List.mem_cons_self ..) i (by simpa [bytes] using hi)).symm
    change (overlay ws (m.write8 w.1 w.2)).write32 p v = overlay ws ((m.write32 p v).write8 w.1 w.2)
    rw [ih _ (fun a h => free a (List.mem_cons_of_mem _ h)),step]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
