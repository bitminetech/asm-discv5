import Proofs.Discv5ShellReceiveMacOSX86InitialDispatch

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_writeN)

namespace Binding

abbrev overlay (edits : ByteEdits) (m : Mem) : Mem := edits.applyTo patchMemory m

theorem overlay_append (x y : ByteEdits) (m : Mem) :
    overlay (x ++ y) m = overlay y (overlay x m) := by
  simp only [overlay,ByteEdits.applyTo,List.foldl_append]

theorem edited_memory (s : Cpu) (edits : ByteEdits) :
    (changeBytes edits s).mem = overlay edits s.mem := by
  induction edits generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih (patch s w.1 w.2)

def replyWith (edits : ByteEdits) (r : Return) : Return :=
  ⟨r.value,overlay edits r.memory⟩

theorem resume_overlay (edits : ByteEdits) (s : Cpu) (abi : NativeVolatile) (r : Return) :
    resume s abi (replyWith edits r) = changeBytes edits (resume s abi r) := by
  induction edits generalizing r with
  | nil => rfl
  | cons w ws ih => exact ih ⟨r.value,patchMemory r.memory w.1 w.2⟩

def stores (p v : Val) : Nat → ByteEdits
  | 0 => []
  | n+1 => (p,v.setWidth 8) :: stores (p+1) (v >>> 8) n

def SameBytes (m n : Mem) := ∀ a, m.read a = n.read a

theorem SameBytes.write {m n : Mem} (h : SameBytes m n) (p : Val) (b : BitVec 8) :
    SameBytes (patchMemory m p b) (n.write p b) := by
  intro a
  by_cases eq : a = p
  · subst a
    rw [patch_here,Mem.read_write_same]
  rw [patch_outside _ _ _ _ eq,Mem.read_write_ne _ _ _ _ eq,h a]

theorem SameBytes.stored {m n : Mem} (h : SameBytes m n) (p v : Val) (k : Nat) :
    SameBytes (overlay (stores p v k) m) (n.writeN p v k) := by
  induction k generalizing m n p v with
  | zero => exact h
  | succ k ih => exact ih (h.write p (v.setWidth 8)) (p+1) (v >>> 8)

theorem SameBytes.writeN {m n : Mem} (h : SameBytes m n) (p v : Val) (k : Nat) :
    SameBytes (m.writeN p v k) (n.writeN p v k) := by
  intro a
  exact ((SameBytes.stored (m := m) (n := m) (fun _ => rfl) p v k a).symm).trans (h.stored p v k a)

theorem overlay_write (edits : ByteEdits) (p v : Val) (k : Nat) (m : Mem)
    (free : ∀ w ∈ edits, ∀ j < k, w.1 ≠ p + BitVec.ofNat 64 j) :
    (overlay edits m).writeN p v k = overlay edits (m.writeN p v k) := by
  induction edits generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (overlay ws (patchMemory m w.1 w.2)).writeN p v k =
      overlay ws (patchMemory (m.writeN p v k) w.1 w.2)
    rw [ih _ (fun a h => free a (List.mem_cons_of_mem _ h)),
      patch_writeN _ _ _ _ _ _ (free w (List.mem_cons_self ..))]

end Binding

end Discv5.ShellReceive.MacOS.X86_64
