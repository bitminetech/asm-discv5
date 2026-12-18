import ImportedProofs.Discv5HandleMessage.RISCV64Head

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def tagTrace (base : Address) (l : Layout) (offset : Nat) :=
  payloadOffsetTrace base l.plaintext.base ++ payloadBaseTrace base ++
    messageTagTrace base (inputStart l offset) ++ bodyTrace base

def tagState (base : Address) (l : Layout) (n : Nat) (offset : Nat) (tag : UInt8) (s : Machine) :=
  let u := payloadOffsetState base (BitVec.ofNat 64 offset) s
  let t := payloadBaseState base l.plaintext.base (BitVec.ofNat 64 offset) u
  let v := messageTagState base (tag.toBitVec.zeroExtend 64) t
  bodyState base l.scratch.base (BitVec.ofNat 64 n) v

theorem tag_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (ptr : s.regs.get? .x9 = some l.plaintext.base)
    (work : s.regs.get? .x26 = some l.scratch.base)
    (length : s.regs.get? .x18 = some (BitVec.ofNat 64 plaintext.size))
    (h : Incoming l (ramView p s) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 8#64))
    (byte : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (inputStart l offset)) :
    BodyReplay base stop s (tagTrace base l offset)
      (tagState base l plaintext.size offset tag s) ∧
    Kept s (tagState base l plaintext.size offset tag s) := by
  have off := h.header.2
  have first := (h.unpack split).1
  rw [view_word] at off
  obtain ⟨a,ka⟩ := payloadOffset_run region pc ptr read off
  let u := payloadOffsetState base (BitVec.ofNat 64 offset) s
  have regU := fun t (k : Kept u t) (e : t.mem = u.mem) => region t (ka.trans k) e
  have origin : u.regs.get? .x9 = some l.plaintext.base :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  have delta : u.regs.get? .x5 = some (BitVec.ofNat 64 offset) := advance_here _ _ _ _ (by decide)
  obtain ⟨b,kb⟩ := payloadBase_run regU (read_put _ _ _) origin delta
  let t := payloadBaseState base l.plaintext.base (BitVec.ofNat 64 offset) u
  have regT := fun w (k : Kept t w) (e : w.mem = t.mem) => regU w (kb.trans k) e
  have src : t.regs.get? .x9 = some (inputStart l offset) := advance_here _ _ _ _ (by decide)
  have atTag : (mappedBytes (view p t) (inputStart l offset + 0#64) 1).zeroExtend 64 =
      tag.toBitVec.zeroExtend 64 := by
    rw [BitVec.add_zero,← first]; rfl
  obtain ⟨c,kc⟩ := messageTag_run regT (read_put _ _ _) src
    (fun w k e => by rw [BitVec.add_zero]; exact byte w ((ka.trans kb).trans k) e) atTag
  let v := messageTagState base (tag.toBitVec.zeroExtend 64) t
  have regV := fun w (k : Kept v w) (e : w.mem = v.mem) => regT w (kc.trans k) e
  have prev26 : v.regs.get? .x26 = some l.scratch.base := by
    unfold v messageTagState t payloadBaseState u payloadOffsetState
    dsimp only
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact work
  have prev18 : v.regs.get? .x18 = some (BitVec.ofNat 64 plaintext.size) := by
    unfold v messageTagState t payloadBaseState u payloadOffsetState
    dsimp only
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact length
  obtain ⟨d,kd⟩ := body_run regV (read_put _ _ _) prev26 prev18
  exact ⟨((a.append b).append c).append d,((ka.trans kb).trans kc).trans kd⟩

end Discv5.HandleMessage.RISCV64
