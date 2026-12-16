import Proofs.Discv5NodesRecordRISCV64Prepare
import Proofs.Discv5OnAddNodeRISCV64Registers

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base window)
open Discv5.OnAddNode.RISCV64 (Extends)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (advanceData OrdinaryWordWrite patchWord patch_word_frame word_regs)
open Discv5.NodeAdd.RISCV64 (Kept volatile)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Staged (l : Layout) (p : Placement) (s t : Machine) : Prop where
  domain : Extends s t
  live : Live p s t
  outside : ∀ physical : Address, (∀ a, l.record.Contains a → physical ≠ p.physical a) →
    t.mem[physical.toNat]? = s.mem[physical.toNat]?

def slot (l : Layout) (off : Nat) := l.record.base + BitVec.ofNat 64 off

structure HeaderAccess (l : Layout) (p : Placement) (s : Machine) (base stop : Address) : Prop where
  valid : l.Valid
  normal : ∀ a, l.record.Contains a → p.ordinary (p.physical a)
  contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off)
  distinct : ∀ a b, l.record.Contains a → l.record.Contains b → p.physical a = p.physical b → a = b
  region : ∀ t, Staged l p s t → Ready p t base stop
  write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (slot l off) (p.physical (slot l off))

variable {l : Layout} {p : Placement} {s t : Machine} {base stop : Address}

theorem Staged.refl (l : Layout) (p : Placement) (s : Machine) : Staged l p s s :=
  ⟨.refl _,⟨.refl _,.same rfl⟩,fun _ _ => rfl⟩

theorem Staged.putReg (h : Staged l p s t) (r : Register) (val : RegisterType r) (ok : volatile r = true) :
    Staged l p s (put t r val) :=
  ⟨h.domain.putReg r val,⟨kept_put h.live.1 r val ok,h.live.2.trans (.same rfl)⟩,h.outside⟩

theorem Staged.advance (h : Staged l p s t) (pc : Address) (r : Register)
    (v : RegisterType r) (ok : volatile r = true) : Staged l p s (advanceData t pc r v) :=
  ((h.putReg .nextPC pc rfl).putReg r v ok).putReg .PC pc rfl

theorem slot_aligned (v : l.Valid) (off : Nat) (fits : off+8 ≤ 24) (aligned : off%8 = 0) :
    (slot l off).toNat % 8 = 0 := by
  have hw := v.workspaceRoom
  have ha := v.workspaceAligned
  unfold slot Layout.record window
  simp only [BitVec.add_assoc,← BitVec.ofNat_add]
  rw [window_base v.workspaceValid (by omega)]
  omega

theorem Staged.patch (h : Staged l p s t) (access : HeaderAccess l p s base stop)
    (off : Nat) (fits : off+8 ≤ 24) (aligned : off%8 = 0) (x : Address) :
    let u := patchWord t (p.physical (slot l off)) x
    Staged l p s u ∧ Stored l (view p t).byteAt (view p u).byteAt off x := by
  intro u
  have cont := access.contiguous off fits aligned
  have memory := patch_word_frame (ordinary := p.ordinary) (s := t)
    (physical := p.physical (slot l off)) (value := x) (fun i fit => by
      rw [← cont i fit]
      exact access.normal _ (store_inside access.valid fits fit))
  have regs : Kept t u := ⟨fun _ _ => by unfold u; rw [word_regs],rfl,rfl,rfl,rfl⟩
  obtain ⟨stored,outer⟩ := store_effect access.valid p t off fits x cont access.distinct
  exact ⟨⟨h.domain.patch _ _,⟨h.live.1.trans regs,h.live.2.trans memory⟩,
    fun a away => (outer a away).trans (h.outside a away)⟩,stored⟩

theorem Staged.store (h : Staged l p s t) (access : HeaderAccess l p s base stop)
    (i : SiteIndex) (off : Nat) (fits : off+8 ≤ 24) (aligned : off%8 = 0) (x : Address) :
    let u := storedWord p base i t (slot l off) x
    Staged l p s u ∧ Stored l (view p t).byteAt (view p u).byteAt off x := by
  have prior := h.putReg .nextPC (fallPC base i) rfl
  obtain ⟨frame,stored⟩ := prior.patch access off fits aligned x
  exact ⟨frame.putReg .PC _ rfl,stored⟩

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

theorem advance_value (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (a : r ≠ .PC) : (advanceData s pc r v).regs.get? r = some v := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put]

theorem store_other (p : Placement) (base : Address) (i : SiteIndex) (s : Machine)
    (addr x : Address) (q : Register) (a : q ≠ .PC) (b : q ≠ .nextPC) :
    (storedWord p base i s addr x).regs.get? q = s.regs.get? q := by
  unfold storedWord
  rw [read_put_other _ _ _ _ a,word_regs,read_put_other _ _ _ _ b]

open Discv5.SetEndpoint.RISCV64 (decodeGPR)

def storeMark (l : Layout) (base : Address) (i : SiteIndex) (off : Nat) :=
  observe (sitePC base i) (siteAt i) (slot l off)

theorem Staged.retire_store (h : Staged l p s t) (access : HeaderAccess l p s base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (off : Nat) (val : Address)
    (op : (siteAt i).scalar = .STORE (imm,src,.Regidx 20,8))
    (disp : imm.signExtend 64 = BitVec.ofNat 64 off) (fit : off+8 ≤ 24) (aligned : off%8 = 0)
    (based : t.regs.get? .x20 = some l.record.base) (loaded : decodeGPR t src = some val) :
    let u := storedWord p base i t (slot l off) val
    BodyReplay base stop t [storeMark l base i off] u ∧ Staged l p s u ∧
      Stored l (view p t).byteAt (view p u).byteAt off val := by
  have ram := access.write _ (h.putReg .nextPC (fallPC base i) rfl).live off fit aligned
  have step := store_dword (access.region _ h) i pc src (.Regidx 20) imm l.record.base val op based loaded
    (by rw [disp]; exact ram) (by rw [disp]; exact slot_aligned access.valid off fit aligned)
  have addr : effectiveAddress t (siteAt i) = slot l off := by
    unfold effectiveAddress
    rw [op]
    change (t.regs.get? .x20).getD 0 + imm.signExtend 64 = _
    rw [based,disp]; rfl
  dsimp only at step
  rw [observed,addr,disp] at step
  exact ⟨step,h.store access i off fit aligned val⟩

theorem store_pc (p : Placement) (base : Address) (i j : SiteIndex) (s : Machine)
    (addr x : Address) (edge : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) :
    (storedWord p base i s addr x).regs.get? .PC = some (sitePC base j) :=
  (read_put _ _ _).trans (congrArg some (pc_add _ i j _ edge))

end Discv5.NodesRecord.RISCV64
