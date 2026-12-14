import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerCopy

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement pushState patchWord)
open Discv5.RISCV64.LinuxRAM
open Discv5.Reseed.RISCV64 (Populated put_populated)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

section Zero
open Discv5.Zero.RISCV64
open Discv5.StoreBE.RISCV64 (pointer)

theorem zero_live {p : Discv5.StoreBE.RISCV64.Placement} {ordinary : Address → Prop}
    {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry p ordinary base s) (run : Completed base s t trace)
    (live : Populated s) : Populated t := by
  have frame : LoadedFrame p ordinary base s s := ⟨.refl s, .refl ordinary s, entry.loaded⟩
  have span : Span (output s) (pointer s) (count s).toNat :=
    fun _ hi => region_byte entry.outputValid hi
  have n : s.regs.get? .x11 = some (BitVec.ofNat 64 (count s).toNat) := by simpa using entry.len
  obtain ⟨u, path, kept, _, _, returned, zero, cursor⟩ :=
    fill_call entry frame (pointer s) (count s).toNat (count s).isLt entry.starts entry.ptr n span
  rw [(Retires.unique run.1 path.erase run.2 returned).1]
  intro r
  have h := live r
  unfold Crypto.RISCV64.SailPort.readGpr at h ⊢
  split
  · rfl
  · rename_i nonzero
    rw [if_neg nonzero, Option.isSome_map] at h
    rw [Option.isSome_map]
    split_gpr r <;> first
      | contradiction
      | exact (congrArg (fun x : Option Address => x.isSome) cursor).trans rfl
      | exact (congrArg (fun x : Option Address => x.isSome) zero).trans rfl
      | rw [kept.regs _ (by rfl)]
        exact h

end Zero

section Action
open Discv5.Action.RISCV64

theorem push_live (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (live : Populated s) : Populated (pushState p s base n) := by
  induction n with
  | zero => exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ live))
  | succ n ih =>
    rw [pushState]
    exact put_populated _ _ _ (show Populated (patchWord _ _ _) from put_populated _ _ _ ih)

theorem into_live (base : Address) (i : SiteIndex) (s : Machine) (r : Gpr) (v : Address)
    (live : Populated s) : Populated (intoReg base i s r v) := by
  have next : Populated (advance base i s) := put_populated _ _ _ live
  unfold intoReg
  apply put_populated
  cases r <;> first | exact next | exact put_populated _ _ _ next

theorem store_live (p : Placement) (base : Address) (i : SiteIndex) (s : Machine)
    (a v : Address) (live : Populated s) : Populated (afterStore p base i s a v) := by
  have next : Populated (advance base i s) := put_populated _ _ _ live
  have stored : Populated (patchWord (advance base i s) (p.physical a) v) := next
  exact put_populated _ _ _ stored

theorem capacity_live (p : Placement) (s : Machine) (base : Address)
    (live : Populated s) : Populated (afterCapacity p s base) := by
  unfold afterCapacity testState minusCount minusHeader capacityLoaded countLoaded bufferLoaded prepArgs
  dsimp only
  apply put_populated
  apply put_populated
  iterate 9 apply into_live
  exact push_live _ _ _ _ live

theorem entered_live (p : Placement) (s : Machine) (base : Address)
    (live : Populated s) : Populated (entered p s base) := by
  unfold entered secondArg firstArg storedCount readyCount atOutput firstReserved
  apply put_populated
  apply put_populated
  apply put_populated
  apply into_live
  apply into_live
  apply store_live
  iterate 3 apply into_live
  exact capacity_live _ _ _ live

theorem returned_live (s u : Machine) (base : Address)
    (live : Populated u) : Populated (returned s u base) := by
  have restore (n : Nat) : Populated (restored s u base n) := by
    induction n with
    | zero => exact live
    | succ n ih =>
      rw [restored]
      unfold Discv5.Bucket.RISCV64.restoreValue
      exact put_populated _ _ _ (put_populated _ _ _ (put_populated _ _ _ ih))
  unfold returned restacked
  apply put_populated
  apply put_populated
  apply into_live
  exact restore 13

theorem action_live {p : Placement} {extent : Nat} {s t : Machine} {base : Address}
    {trace : Transcript} (entry : Entry p extent s base)
    (run : Completed base s t trace) (live : Populated s) : Populated t := by
  by_cases fits : size s ≤ available p s
  · obtain ⟨v, frame, zero, done, _⟩ := successful_run RISCV64.discv5_zero.equal entry fits
    rw [(Completed.unique entry run done).1]
    have filled := zero_live (zero_entry entry frame fits) zero (entered_live _ _ _ live)
    apply returned_live
    unfold emitted writtenKind writtenSize
    exact into_live _ _ _ _ _ (store_live _ _ _ _ _ _ (store_live _ _ _ _ _ _ filled))
  · obtain ⟨done, _⟩ := rejected_run entry (Nat.lt_of_not_ge fits)
    rw [(Completed.unique entry run done).1]
    exact returned_live _ _ _ (capacity_live _ _ _ live)

end Action
end Discv5.SendWhoareyou.RISCV64
