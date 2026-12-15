import Proofs.Discv5ShellReceiveMacOSArm64QueueVisit

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

structure CopyMap (watch : BitVec 64 → Prop) (c : Context) (f : Memory → Memory) : Prop where
  frame : ∀ m, Changes (localWrite c) m (f m)
  loader : ∀ (_area : LoadArea watch c) (writes : ByteEdits),
    Binding.Supported (c.base-Linked.base) c.sp writes →
    ∀ m, f (Binding.overlay writes m) = Binding.overlay writes (f m)

namespace CopyMap

variable {f : Memory → Memory}

theorem identity (c : Context) : CopyMap watch c (fun m => m) :=
  ⟨fun _ => Changes.refl _ _,fun _ _ _ _ => rfl⟩

theorem errno (c : Context) (err : UInt32) :
    CopyMap watch c (fun m => m.write32 c.process.errnoAddress err.toBitVec) :=
  ⟨fun _ => (Changes.refl _ _).word _ (fun j hj => .inr ⟨j,hj,rfl⟩),
    fun area writes support m => Binding.overlay_dword writes _ _ m
      (fun w hw => (area.data _ (.inl (support w hw))).2)⟩

private theorem local_bytes (c : Context) (off count : Nat) (fit : off+count ≤ 272) :
    Changes.Allows (localWrite c) (c.sp+BitVec.ofNat 64 off) count := by
  intro j hj
  refine .inl ⟨off+j,by omega,?_⟩
  rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem half (h : CopyMap watch c f) (off : Nat) (v : BitVec 16) (fit : off+2 ≤ 272) :
    CopyMap watch c (fun m => (f m).write16 (c.sp+BitVec.ofNat 64 off) v) := by
  refine ⟨fun m => (h.frame m).half _ (local_bytes c off _ fit),?_⟩
  intro area writes support m
  rw [h.loader area writes support]
  have safe := fun w hw => (area.data _ (.inl (support w hw))).1.subspan off 2 fit
  generalize f m = u
  clear support
  induction writes generalizing u with
  | nil => rfl
  | cons w ws ih =>
    let p := c.sp+BitVec.ofNat 64 off
    change (Binding.overlay ws (u.write8 w.1 w.2)).write16 p v =
      Binding.overlay ws ((u.write16 p v).write8 w.1 w.2)
    rw [ih (fun a m => safe a (List.mem_cons_of_mem _ m)),
      patch_write16 _ _ _ _ _ (safe w (List.mem_cons_self ..))]

theorem word (h : CopyMap watch c f) (off : Nat) (v : BitVec 32) (fit : off+4 ≤ 272) :
    CopyMap watch c (fun m => (f m).write32 (c.sp+BitVec.ofNat 64 off) v) := by
  refine ⟨fun m => (h.frame m).word _ (local_bytes c off _ fit),?_⟩
  intro area writes support m
  rw [h.loader area writes support]
  have safe := fun w hw => (area.data _ (.inl (support w hw))).1.subspan off 4 fit
  exact Binding.overlay_dword _ _ _ _ safe

theorem quad (h : CopyMap watch c f) (off : Nat) (v : BitVec 64) (fit : off+8 ≤ 272) :
    CopyMap watch c (fun m => (f m).write64 (c.sp+BitVec.ofNat 64 off) v) := by
  refine ⟨fun m => Timer.quad (h.frame m) _ (local_bytes c off _ fit),?_⟩
  intro area writes support m
  rw [h.loader area writes support]
  have safe := fun w hw => (area.data _ (.inl (support w hw))).1.subspan off 8 fit
  generalize f m = u
  clear support
  induction writes generalizing u with
  | nil => rfl
  | cons w ws ih =>
    let p := c.sp+BitVec.ofNat 64 off
    change (Binding.overlay ws (u.write8 w.1 w.2)).write64 p v =
      Binding.overlay ws ((u.write64 p v).write8 w.1 w.2)
    rw [ih (fun a m => safe a (List.mem_cons_of_mem _ m)),
      patch_write64 _ _ _ _ _ (safe w (List.mem_cons_self ..))]

end CopyMap

theorem Invocation.copy_visit {f : Memory → Memory} {value : Address}
    (h : Invocation c site s arg abi ⟨value,f s.mem⟩ tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) (copy : CopyMap watch c f) :
    Visit watch c site s arg abi ⟨value,f s.mem⟩ t l
      (fun dest reply => reply = ⟨value,f dest.mem⟩) := by
  apply h.visit active current area (copy.frame _)
  intro writes support dest mem
  rw [mem,copy.loader area writes support]
  rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
