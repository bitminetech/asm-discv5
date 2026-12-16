import Proofs.Discv5SendMessageRISCV64Branch

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)

/-- Registers change only through the wrapper ABI. The three word writes
    constructing a ByteList are confined to its header. -/
inductive HeaderEdits (p : Placement) (h : Address) (s : Machine) : Machine → Prop where
  | start : HeaderEdits p h s s
  | regs {t u : Machine} : HeaderEdits p h s t → Kept t u → u.mem = t.mem → HeaderEdits p h s u
  | word {t : Machine} (off : Nat) (val : Address) : HeaderEdits p h s t → off + 8 ≤ 24 → off%8 = 0 →
      HeaderEdits p h s (patchWord t (p.physical (h + BitVec.ofNat 64 off)) val)

variable {p : Placement} {base stop h : Address} {s t : Machine}

theorem HeaderEdits.kept (edit : HeaderEdits p h s t) : Kept s t := by
  induction edit with
  | start => exact .refl _
  | regs _ k _ ih => exact ih.trans k
  | word _ _ _ _ _ ih =>
    exact ih.trans ⟨fun _ _ => by rw [word_regs],rfl,rfl,rfl,rfl⟩

theorem HeaderEdits.putReg (edit : HeaderEdits p h s t) (r : Register)
    (x : RegisterType r) (ok : volatile r = true) :
    HeaderEdits p h s (put t r x) :=
  edit.regs (kept_put (.refl t) _ _ ok) rfl

theorem HeaderEdits.advance (edit : HeaderEdits p h s t) (pc : Address)
    (r : Register) (x : RegisterType r) (ok : volatile r = true) :
    HeaderEdits p h s (advanceData t pc r x) :=
  edit.regs (advance_kept (.refl t) _ _ _ ok) rfl

structure HeaderAccess (p : Placement) (base stop h : Address) (s : Machine) : Prop where
  aligned : ∀ off : Nat, off+8 ≤ 24 → off%8 = 0 → (h + BitVec.ofNat 64 off).toNat % 8 = 0
  region : ∀ t, HeaderEdits p h s t → Ready p t base stop
  write : ∀ t, HeaderEdits p h s t → ∀ off : Nat, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (h + BitVec.ofNat 64 off) (p.physical (h + BitVec.ofNat 64 off))

theorem HeaderEdits.store (edit : HeaderEdits p h s t) (grant : HeaderAccess p base stop h s)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (off : Nat) (value : Address)
    (op : (siteAt i).scalar = .STORE (imm,src,dst,8))
    (disp : imm.signExtend 64 = BitVec.ofNat 64 off) (fit : off+8 ≤ 24) (align : off%8 = 0)
    (based : decodeGPR t dst = some h) (loaded : decodeGPR t src = some value)
    (visible : dataRegister t dst = h) :
    let addr := h + BitVec.ofNat 64 off
    let u := storedWord p base i t addr value
    BodyReplay base stop t [observe (sitePC base i) (siteAt i) addr] u ∧ HeaderEdits p h s u := by
  have prep := edit.putReg .nextPC (fallPC base i) rfl
  have ram := grant.write _ prep off fit align
  have run := store_dword (grant.region _ edit) i pc src dst imm h value op based loaded
    (by rw [disp]; exact ram) (by rw [disp]; exact grant.aligned off fit align)
  have location : effectiveAddress t (siteAt i) = h + BitVec.ofNat 64 off := by
    unfold effectiveAddress
    rw [op]
    change dataRegister t dst + imm.signExtend 64 = _
    rw [visible,disp]
  dsimp only at run
  rw [observed,location,disp] at run
  exact ⟨run,(prep.word off value fit align).putReg .PC _ rfl⟩

end Discv5.SendMessage.RISCV64
