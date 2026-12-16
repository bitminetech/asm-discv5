import Proofs.Discv5NodesRecordRISCV64CopyRun
import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite advanceData patchWord word_regs patch_word_outside
  patch_word_frame pushState)
open Discv5.NodeAdd.RISCV64 (Kept volatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

structure ScratchLoan (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  valid : l.Valid
  header : HeaderEntry l p s base
  text : ∀ a b, (callerCode base).Contains a → l.workspace.Contains b → p.physical a ≠ p.physical b
  normal : ∀ a, l.decoder.Contains a → p.ordinary (p.physical a)
  contiguous : Contiguous p l.decoder.base
  apart : ∀ a b, l.record.Contains a → l.decoder.Contains b → p.physical a ≠ p.physical b
  write : ∀ t, Live p s t → OrdinaryWordWrite t l.decoder.base (p.physical l.decoder.base)
  aligned : Sail.BitVec.access (childPC base .decode) 0 = 0#1

structure ScratchFrame (l : Layout) (p : Placement) (s t u : Machine) : Prop where
  live : Live p s u
  outside : ∀ addr : Address, (∀ a, l.decoder.Contains a → addr ≠ p.physical a) →
    u.mem[addr.toNat]? = t.mem[addr.toNat]?

variable {l : Layout} {d : Descriptor l} {p : Placement} {s t u : Machine} {base : Address}

theorem ScratchFrame.initial (l : Layout) (h : Live p s t) : ScratchFrame l p s t t :=
  ⟨h,fun _ _ => rfl⟩

theorem ScratchFrame.putReg (h : ScratchFrame l p s t u)
    (r : Register) (x : RegisterType r) (ok : volatile r = true) :
    ScratchFrame l p s t (put u r x) :=
  ⟨⟨kept_put h.live.1 r x ok,h.live.2.trans (.same rfl)⟩,h.outside⟩

theorem ScratchFrame.advance (h : ScratchFrame l p s t u) (pc : Address)
    (r : Register) (x : RegisterType r) (ok : volatile r = true) :
    ScratchFrame l p s t (advanceData u pc r x) :=
  ((h.putReg .nextPC pc rfl).putReg r x ok).putReg .PC pc rfl

theorem ScratchFrame.ready (h : ScratchFrame l p s t u) (loan : ScratchLoan l p s base)
    (post : CopyResume d p base s t) : Ready p u base (link s) := by
  apply loan.header.ready h.live
  intro i hi
  let a := base + BitVec.ofNat 64 i
  have own : (callerCode base).Contains a := by
    apply offset_in_region loan.header.save.callerValid
    change i < 442 at hi
    change i < 444
    omega
  have m := h.outside (p.physical a) (fun b hit => loan.text a b own ((Layout.decoder_inside loan.valid).2 b hit))
  have n := post.frame (p.physical a) (fun b hit => loan.text a b own ((Layout.record_inside loan.valid).2 b hit))
  have before := (ready_after_save loan.header.save (setup loan.header.save).2).loaded i hi
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) (m.trans n)).trans before

theorem ScratchFrame.patch (h : ScratchFrame l p s t u) (loan : ScratchLoan l p s base)
    (x : Address) : ScratchFrame l p s t (patchWord u (p.physical l.decoder.base) x) := by
  have mem := patch_word_frame (ordinary := p.ordinary) (s := u)
    (physical := p.physical l.decoder.base) (value := x) (fun i hi => by
      rw [← loan.contiguous i hi]
      exact loan.normal _ (Layout.decoder_header loan.valid hi))
  have kept : Kept u (patchWord u (p.physical l.decoder.base) x) :=
    ⟨fun _ _ => by rw [word_regs],rfl,rfl,rfl,rfl⟩
  refine ⟨⟨h.live.1.trans kept,h.live.2.trans mem⟩,?_⟩
  intro physical out
  apply Eq.trans _ (h.outside physical out)
  apply patch_word_outside
  intro i hi
  rw [← loan.contiguous i hi]
  exact out _ (Layout.decoder_header loan.valid hi)

theorem load_upper {stop : Address} (ready : Ready p u base stop)
    (i j : SiteIndex) (pc : u.regs.get? .PC = some (sitePC base i)) (x : Address)
    (eff : ∀ m, (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m .x17 x))
    (obs : observed u (sitePC base i) (siteAt i) = mark base i)
    (edge : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) :
    BodyReplay base stop u [mark base i] (advanceData u (sitePC base j) .x17 x) := by
  have next : (put (put u .nextPC (fallPC base i)) .x17 x).regs.get? .nextPC = some (fallPC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := retire_at ready i pc (eff (put u .nextPC (fallPC base i))) next
  rw [obs,fallPC,pc_add _ i j _ edge] at step
  exact step

private theorem shift (m : Machine) (known : m.regs.get? .x5 = some 5#64) :
    (execute_SHIFTIOP 11 (.Regidx 5) (.Regidx 5) .SLLI).run m =
      .ok (.Retire_Success ()) (put m .x5 10240#64) := by
  have read : (rX_bits (.Regidx 5)).run m = .ok 5#64 m := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read m .x5 5#64 known]
  simp only [execute_SHIFTIOP,run_bind,read,run_pure]
  rfl

theorem capacity_shift {stop : Address} (ready : Ready p u base stop)
    (pc : u.regs.get? .PC = some (sitePC base 53)) (x5 : u.regs.get? .x5 = some 5#64) :
    BodyReplay base stop u [mark base 53] (advanceData u (sitePC base 54) .x5 10240#64) := by
  let m := put u .nextPC (fallPC base 53)
  have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 53).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 10240#64) :=
    shift m ((read_put_other _ _ _ _ (by decide)).trans x5)
  have next : (put m .x5 10240#64).regs.get? .nextPC = some (fallPC base 53) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := retire_at ready 53 pc eff next
  unfold m fallPC at step
  rw [pc_add _ 53 54 _ rfl] at step
  exact step

end Discv5.NodesRecord.RISCV64
