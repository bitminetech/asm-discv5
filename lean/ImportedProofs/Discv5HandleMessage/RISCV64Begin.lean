import ImportedProofs.Discv5HandleMessage.RISCV64Tag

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

def beginState (base : Address) (l : Layout) (n offset : Nat) (tag : UInt8) (s : Machine) :=
  tagState base l n offset tag (headState base l n s)

theorem begin_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (h : Incoming l (ramView p s) plaintext offset)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 16#64))
    (size : 0 < body.size)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 8#64))
    (byte : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (inputStart l offset)) :
    BodyReplay base stop s
      (headTrace base l ++ tagTrace base l offset) (beginState base l plaintext.size offset tag s) ∧
    Kept s (beginState base l plaintext.size offset tag s) ∧
      (beginState base l plaintext.size offset tag s).regs.get? .PC = some (sitePC base 28) := by
  have large : ¬ plaintext.size < 2 := by have := (h.unpack split).2.2; omega
  obtain ⟨a,k,atHead⟩ := head_run region pc arg h grant
  rw [if_neg large] at atHead
  let t := headState base l plaintext.size s
  have ptr : t.regs.get? .x9 = some l.plaintext.base := by
    unfold t headState shortBodyState branchState countState plainState
    dsimp only
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  have work : t.regs.get? .x26 = some l.scratch.base := by
    unfold t headState shortBodyState branchState countState plainState
    dsimp only
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  have len : t.regs.get? .x18 = some (BitVec.ofNat 64 plaintext.size) := by
    unfold t headState shortBodyState branchState countState
    dsimp only
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  obtain ⟨b,kb⟩ := tag_run (p := p) (stop := stop) (s := t)
    (fun w kw e => region w (k.trans kw) e) atHead ptr work len h split
    (fun w kw e => read w (k.trans kw) e) (fun w kw e => byte w (k.trans kw) e)
  exact ⟨a.append b,k.trans kb,read_put _ _ _⟩

private theorem decCount (n : Nat) : BitVec.ofNat 64 (n+1) + (-1) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem begin_args (base : Address) (l : Layout) (n offset : Nat) (tag : UInt8) (s : Machine) :
    let t := beginState base l (n+1) offset tag s
    t.regs.get? .x19 = some (encodedArea l).base ∧
    t.regs.get? .x5 = some (BitVec.ofNat 64 n) ∧
    t.regs.get? .x20 = some (tag.toBitVec.zeroExtend 64) ∧ t.mem = s.mem := by
  dsimp only [beginState,tagState,bodyState,messageTagState]
  refine ⟨?_,?_,?_,rfl⟩
  · rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)
  · rw [advance_here _ _ _ _ (by decide),decCount]
  · repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_here _ _ _ _ (by decide)

end Discv5.HandleMessage.RISCV64
