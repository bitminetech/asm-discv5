import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.ARM64PutRun

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedARM64
open Arm64 (State)
open Bucket.ARM64 (stack)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

structure PutStack (l : Layout) (base : Word) (s : State) : Prop where
  lower : 96 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  localAligned : (Bucket.ARM64.stack s).base.toNat % 16 = 0
  findLower : 96 ≤ (findEntryProxy base s).sp.toNat
  upper : Within (childArea s.sp 96) l.stack
  saved : ∀ a, Zero.ARM64.Within (Bucket.ARM64.stack s).base 96 a → l.stack.Contains a
  nested : ∀ a, (SessionFind.ARM64.stack (findEntryProxy base s)).Contains a → l.stack.Contains a
  apart : ∀ a, Zero.ARM64.Within (Bucket.ARM64.stack s).base 96 a →
    ¬(SessionFind.ARM64.stack (findEntryProxy base s)).Contains a

theorem put_stack_bounds (v : l.Valid d) (call : AtChild base l q .put s) (target : Word) :
    PutStack l target s := by
  obtain ⟨lower,whole⟩ := local_slice (depth := 192) v (by decide) call.sp
  have upper := put_stack v call.sp 96 (by decide)
  have align : s.sp.toNat % 16 = 0 := call.sp ▸ call.aligned
  have mid : (s.sp - 96#64).toNat = s.sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.sp.toNat; omega)]; rfl
  have bot : (s.sp - 192#64).toNat = s.sp.toNat - 192 := by
    rw [BitVec.toNat_sub_of_le (by change 192 ≤ s.sp.toNat; omega)]; rfl
  have find : (SessionFind.ARM64.stack (findEntryProxy target s)).base = s.sp - 192#64 := by
    change s.sp - 96#64 - 96#64 = _
    rw [BitVec.sub_sub]; rfl
  refine ⟨by omega,align,?_,?_,upper,fun a h => upper.2 a (ofWithin _ upper.1 h),?_,?_⟩
  · change (s.sp - 96#64).toNat % 16 = 0
    omega
  · change 96 ≤ (s.sp - 96#64).toNat
    omega
  · intro a h
    apply whole.2
    rw [Baseline.Region.Contains,find] at h
    exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 96 ≤ 192) _)⟩
  · intro a h overlap
    have lo : (s.sp-96#64).toNat ≤ a.toNat := (ofWithin _ upper.1 h).1
    have hi := overlap.2
    rw [find] at hi
    change a.toNat < (s.sp - 192#64).toNat + 96 at hi
    omega

end Discv5.OnHandshake.ARM64
