import Proofs.Discv5NodesRecordRISCV64Staging

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (advanceData)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layout} {p : Placement} {s : Machine} {base stop : Address}

def headerTrace (l : Layout) (base : Address) : List Access :=
  [mark base 32,mark base 33,mark base 34,storeMark l base 35 16,
   mark base 36,storeMark l base 37 0,mark base 38,storeMark l base 39 8]

def headerState (l : Layout) (size : Address) (p : Placement) (base : Address) (s : Machine) :=
  let a := advanceData s (sitePC base 33) .x17 12288#64
  let b := advanceData a (sitePC base 34) .x17 10688#64
  let c := advanceData b (sitePC base 35) .x20 l.record.base
  let d := storedWord p base 35 c (slot l 16) size
  let e := advanceData d (sitePC base 37) .x17 328#64
  let f := storedWord p base 37 e (slot l 0) 328#64
  let g := advanceData f (sitePC base 39) .x17 24#64
  storedWord p base 39 g (slot l 8) 24#64

theorem header_effect {size : Address} (h : HeaderAccess l p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32)) (work : s.regs.get? .x26 = some l.workspace.base)
    (len : s.regs.get? .x22 = some size) :
    ∃ t, t = headerState l size p base s ∧ BodyReplay base stop s (headerTrace l base) t ∧ Staged l p s t ∧
      Header l (view p t).byteAt size ∧ t.regs.get? .PC = some (sitePC base 40) ∧
      t.regs.get? .x20 = some l.record.base ∧ t.regs.get? .x26 = some l.workspace.base ∧
      t.regs.get? .x22 = some size ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x21 = s.regs.get? .x21 ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let a := advanceData s (sitePC base 33) .x17 12288#64
  let b := advanceData a (sitePC base 34) .x17 10688#64
  let c := advanceData b (sitePC base 35) .x20 l.record.base
  let d := storedWord p base 35 c (slot l 16) size
  let e := advanceData d (sitePC base 37) .x17 328#64
  let f := storedWord p base 37 e (slot l 0) 328#64
  let g := advanceData f (sitePC base 39) .x17 24#64
  let u := storedWord p base 39 g (slot l 8) 24#64
  have init := Staged.refl l p s
  have ka : Staged l p s a := init.advance _ _ _ rfl
  have kb : Staged l p s b := ka.advance _ _ _ rfl
  have kc : Staged l p s c := kb.advance _ _ _ rfl
  have r32 : BodyReplay base stop s [mark base 32] a := by
    let z := put (put s .nextPC (fallPC base 32)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 32).scalar).run
        (put s .nextPC (fallPC base 32)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 32) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have step := retire_at (h.region _ init) 32 pc eff next
    unfold z fallPC at step
    rw [pc_add _ 32 33 _ rfl] at step
    exact step
  have r33 : BodyReplay base stop a [mark base 33] b := by
    have prior : a.regs.get? .x17 = some 12288#64 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (h.region _ ka) 33 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1600) 12288 rfl prior
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  have wb : b.regs.get? .x26 = some l.workspace.base := by
    unfold b a
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),work]
  have r34 : BodyReplay base stop b [mark base 34] c := by
    have prior : b.regs.get? .x17 = some 10688#64 := advance_value _ _ _ _ (by decide)
    have run := add_registers (h.region _ kb) 34 (read_put _ _ _) (.Regidx 17) (.Regidx 26)
      (.Regidx 20) l.workspace.base 10688 rfl wb prior
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have lc : c.regs.get? .x22 = some size := by
    unfold c b a
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact len
  have rc : c.regs.get? .x20 = some l.record.base := advance_value _ _ _ _ (by decide)
  obtain ⟨r35,kd,count⟩ := kc.retire_store h 35 (read_put _ _ _) (.Regidx 22) 16 16 size
    rfl rfl (by decide) rfl rc lc
  change Staged l p s d at kd
  have ke : Staged l p s e := kd.advance _ _ _ rfl
  have r36 : BodyReplay base stop d [mark base 36] e := by
    have run := add_register_immediate (h.region _ kd) 36 (store_pc p base 35 36 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 328 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have re : e.regs.get? .x20 = some l.record.base := by
    unfold e d
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),rc]
  have cap : e.regs.get? .x17 = some 328#64 := advance_value _ _ _ _ (by decide)
  obtain ⟨r37,kf,capacity⟩ := ke.retire_store h 37 (read_put _ _ _) (.Regidx 17) 0 0 328#64
    rfl rfl (by decide) rfl re cap
  change Staged l p s f at kf
  have kg : Staged l p s g := kf.advance _ _ _ rfl
  have r38 : BodyReplay base stop f [mark base 38] g := by
    have run := add_register_immediate (h.region _ kf) 38 (store_pc p base 37 38 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have rg : g.regs.get? .x20 = some l.record.base := by
    unfold g f
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),re]
  have start : g.regs.get? .x17 = some 24#64 := advance_value _ _ _ _ (by decide)
  obtain ⟨r39,ku,offset⟩ := kg.retire_store h 39 (read_put _ _ _) (.Regidx 17) 8 8 24#64
    rfl rfl (by decide) rfl rg start
  have path := r32.append (r33.append (r34.append (r35.append (r36.append (r37.append (r38.append r39))))))
  refine ⟨u,rfl,path,ku,stored_header count capacity offset,store_pc p base 39 40 _ _ _ rfl,?_,?_,?_,?_,?_,?_⟩
  · unfold u
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),rg]
  all_goals
    unfold u g f e d c b a
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact work | exact len

end Discv5.NodesRecord.RISCV64
