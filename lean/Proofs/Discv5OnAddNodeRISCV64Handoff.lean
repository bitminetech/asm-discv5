import Proofs.Discv5OnAddNodeRISCV64Staging

namespace Discv5.OnAddNode.RISCV64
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
  [mark base 19,mark base 20,mark base 21,storeMark l base 22 16,
   mark base 23,storeMark l base 24 0,mark base 25,storeMark l base 26 8]

def headerState (l : Layout) (p : Placement) (base : Address) (s : Machine) :=
  let a := advanceData s (sitePC base 20) .x17 12288#64
  let b := advanceData a (sitePC base 21) .x17 10688#64
  let c := advanceData b (sitePC base 22) .x19 l.record.base
  let d := storedWord p base 22 c (slot l 16) l.lengthWord
  let e := advanceData d (sitePC base 24) .x17 328#64
  let f := storedWord p base 24 e (slot l 0) 328#64
  let g := advanceData f (sitePC base 26) .x17 24#64
  storedWord p base 26 g (slot l 8) 24#64

theorem header_effect (h : HeaderAccess l p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19)) (work : s.regs.get? .x26 = some l.workspace.base)
    (len : s.regs.get? .x18 = some l.lengthWord) :
    ∃ t, t = headerState l p base s ∧ BodyReplay base stop s (headerTrace l base) t ∧ Staged l p s t ∧
      Header l (view p t).byteAt ∧ t.regs.get? .PC = some (sitePC base 27) ∧
      t.regs.get? .x19 = some l.record.base ∧ t.regs.get? .x26 = some l.workspace.base ∧
      t.regs.get? .x18 = some l.lengthWord ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x2 = s.regs.get? .x2 := by
  let a := advanceData s (sitePC base 20) .x17 12288#64
  let b := advanceData a (sitePC base 21) .x17 10688#64
  let c := advanceData b (sitePC base 22) .x19 l.record.base
  let d := storedWord p base 22 c (slot l 16) l.lengthWord
  let e := advanceData d (sitePC base 24) .x17 328#64
  let f := storedWord p base 24 e (slot l 0) 328#64
  let g := advanceData f (sitePC base 26) .x17 24#64
  let u := storedWord p base 26 g (slot l 8) 24#64
  have init := Staged.refl l p s
  have ka : Staged l p s a := init.advance _ _ _ rfl
  have kb : Staged l p s b := ka.advance _ _ _ rfl
  have kc : Staged l p s c := kb.advance _ _ _ rfl
  have r19 : BodyReplay base stop s [mark base 19] a := by
    let z := put (put s .nextPC (fallPC base 19)) .x17 12288#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 19).scalar).run
        (put s .nextPC (fallPC base 19)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 19) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have step := retire_at (h.region _ init) 19 pc eff next
    unfold z fallPC at step
    rw [pc_add _ 19 20 _ rfl] at step
    exact step
  have r20 : BodyReplay base stop a [mark base 20] b := by
    have prior : a.regs.get? .x17 = some 12288#64 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (h.region _ ka) 20 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1600) 12288 rfl prior
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have wb : b.regs.get? .x26 = some l.workspace.base := by
    unfold b a
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),work]
  have r21 : BodyReplay base stop b [mark base 21] c := by
    have prior : b.regs.get? .x17 = some 10688#64 := advance_value _ _ _ _ (by decide)
    have run := add_registers (h.region _ kb) 21 (read_put _ _ _) (.Regidx 17) (.Regidx 26)
      (.Regidx 19) l.workspace.base 10688 rfl wb prior
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have lc : c.regs.get? .x18 = some l.lengthWord := by
    unfold c b a
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact len
  have rc : c.regs.get? .x19 = some l.record.base := advance_value _ _ _ _ (by decide)
  obtain ⟨r22,kd,count⟩ := kc.retire_store h 22 (read_put _ _ _) (.Regidx 18) 16 16 l.lengthWord
    rfl rfl (by decide) rfl rc lc
  change Staged l p s d at kd
  have ke : Staged l p s e := kd.advance _ _ _ rfl
  have r23 : BodyReplay base stop d [mark base 23] e := by
    have run := add_register_immediate (h.region _ kd) 23 (store_pc p base 22 23 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 328 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have re : e.regs.get? .x19 = some l.record.base := by
    unfold e d
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),rc]
  have cap : e.regs.get? .x17 = some 328#64 := advance_value _ _ _ _ (by decide)
  obtain ⟨r24,kf,capacity⟩ := ke.retire_store h 24 (read_put _ _ _) (.Regidx 17) 0 0 328#64
    rfl rfl (by decide) rfl re cap
  change Staged l p s f at kf
  have kg : Staged l p s g := kf.advance _ _ _ rfl
  have r25 : BodyReplay base stop f [mark base 25] g := by
    have run := add_register_immediate (h.region _ kf) 25 (store_pc p base 24 25 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have rg : g.regs.get? .x19 = some l.record.base := by
    unfold g f
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),re]
  have start : g.regs.get? .x17 = some 24#64 := advance_value _ _ _ _ (by decide)
  obtain ⟨r26,ku,offset⟩ := kg.retire_store h 26 (read_put _ _ _) (.Regidx 17) 8 8 24#64
    rfl rfl (by decide) rfl rg start
  have path := r19.append (r20.append (r21.append (r22.append (r23.append (r24.append (r25.append r26))))))
  refine ⟨u,rfl,path,ku,stored_header count capacity offset,store_pc p base 26 27 _ _ _ rfl,?_,?_,?_,?_,?_⟩
  · unfold u
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),rg]
  all_goals
    unfold u g f e d c b a
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact work | exact len

def prepareTrace (l : Layout) (base : Address) :=
  headerTrace l base ++ [mark base 27,mark base 28,mark base 29,mark base 30]

def handoff (l : Layout) (p : Placement) (base : Address) (s : Machine) :=
  let m := headerState l p base s
  let a := advanceData m (sitePC base 28) .x10 l.recordData.base
  let b := advanceData a (sitePC base 29) .x11 l.payload.base
  let c := advanceData b (sitePC base 30) .x12 l.lengthWord
  called c (childPC base .copy) (sitePC base 31)

theorem prepare_run (h : HeaderAccess l p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19)) (work : s.regs.get? .x26 = some l.workspace.base)
    (len : s.regs.get? .x18 = some l.lengthWord) (event : s.regs.get? .x9 = some l.event.base)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    ∃ t, t = handoff l p base s ∧ BodyReplay base stop s (prepareTrace l base) t ∧ Staged l p s t ∧
      Header l (view p t).byteAt ∧ t.regs.get? .PC = some (childPC base .copy) ∧
      t.regs.get? .x1 = some (sitePC base 31) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      t.regs.get? .x10 = some l.recordData.base ∧ t.regs.get? .x11 = some l.payload.base ∧
      t.regs.get? .x12 = some l.lengthWord ∧ t.regs.get? .x19 = some l.record.base ∧
      t.regs.get? .x26 = some l.workspace.base := by
  obtain ⟨m,eq,path,km,header,at27,record,workspace,size,source,sp⟩ := header_effect h pc work len
  let a := advanceData m (sitePC base 28) .x10 l.recordData.base
  let b := advanceData a (sitePC base 29) .x11 l.payload.base
  let c := advanceData b (sitePC base 30) .x12 l.lengthWord
  let u := called c (childPC base .copy) (sitePC base 31)
  have ka : Staged l p s a := km.advance _ _ _ rfl
  have kb : Staged l p s b := ka.advance _ _ _ rfl
  have kc : Staged l p s c := kb.advance _ _ _ rfl
  have r27 : BodyReplay base stop m [mark base 27] a := by
    have run := add_register_immediate (h.region _ km) 27 at27
      (.Regidx 19) (.Regidx 10) 24 l.record.base rfl record
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    unfold a
    rw [record_offset]
    exact run
  have r28 : BodyReplay base stop a [mark base 28] b := by
    have src : a.regs.get? .x9 = some l.event.base := by
      unfold a
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),source,event]
    have run := add_register_immediate (h.region _ ka) 28 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 24 l.event.base rfl src
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have r29 : BodyReplay base stop b [mark base 29] c := by
    have n : b.regs.get? .x18 = some l.lengthWord := by
      unfold b a
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide),size]
    have run := move_register (h.region _ kb) 29 (read_put _ _ _) (.Regidx 18) (.Regidx 12) l.lengthWord rfl n
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have r30 : BodyReplay base stop c [mark base 30] u :=
    call (h.region _ kc) 30 31 (read_put _ _ _) .copy (-15490) rfl rfl rfl aligned
      (h.region _ (kc.putReg .nextPC _ rfl)).compressed
  have ku : Staged l p s u := ((kc.putReg .nextPC _ rfl).putReg .x1 _ rfl).putReg .PC _ rfl
  refine ⟨u,by rw [handoff,← eq],path.append (r27.append (r28.append (r29.append r30))),ku,header,read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold u called c b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact sp | exact record | exact workspace | exact advance_value _ _ _ _ (by decide)

end Discv5.OnAddNode.RISCV64
