import Proofs.Discv5NodesRecordRISCV64Scratch

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Discv5.OnAddNode.RISCV64 (Extends)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (advanceData patchWord pushState)

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

def invokeTrace (l : Layout) (base : Address) : List Access :=
  [mark base 49,mark base 50,mark base 51,mark base 52,mark base 53,
   observe (sitePC base 54) (siteAt 54) l.decoder.base,
   mark base 55,mark base 56,mark base 57,mark base 58,mark base 59]

structure DecodeSite {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address) (s u : Machine) : Prop where
  domain : Extends s u
  pc : u.regs.get? .PC = some (childPC base .decode)
  ret : u.regs.get? .x1 = some (sitePC base 60)
  live : Live p s u
  sp : u.regs.get? .x2 = some l.childSP
  input : u.regs.get? .x10 = some l.record.base
  scratch : u.regs.get? .x11 = some l.decoder.base
  output : u.regs.get? .x12 = some l.output.base
  work : u.regs.get? .x26 = some l.workspace.base
  record : u.regs.get? .x20 = some l.record.base
  request : u.regs.get? .x18 = some l.request.base
  lookup : u.regs.get? .x19 = some l.lookup
  bytes : RecordAt (recordView l (view p u).byteAt) desc.wire
  capacity : mappedBytes (view p u) l.decoder.base 8 = 10240#64
  frame : ∀ addr : Address, (∀ a, l.record.Contains a → addr ≠ p.physical a) →
    (∀ a, l.decoder.Contains a → addr ≠ p.physical a) →
    u.mem[addr.toNat]? = (pushState p s base 13).mem[addr.toNat]?

def invoke (l : Layout) (p : Placement) (base : Address) (t : Machine) :=
  let a := advanceData t (sitePC base 50) .x17 12288#64
  let b := advanceData a (sitePC base 51) .x17 13536#64
  let c := advanceData b (sitePC base 52) .x11 l.decoder.base
  let d := advanceData c (sitePC base 53) .x5 5#64
  let e := advanceData d (sitePC base 54) .x5 10240#64
  let f := storedWord p base 54 e l.decoder.base 10240#64
  let g := advanceData f (sitePC base 56) .x10 l.record.base
  let j := advanceData g (sitePC base 57) .x17 4096#64
  let k := advanceData j (sitePC base 58) .x17 2264#64
  let z := advanceData k (sitePC base 59) .x12 l.output.base
  called z (childPC base .decode) (sitePC base 60)

theorem invoke_run {l : Layout} {desc : Descriptor l} {p : Placement} {s t : Machine} {base : Address}
    (post : CopyResume desc p base s t) (loan : ScratchLoan l p s base) (small : desc.wire.size ≤ 300) :
    ∃ u, u = invoke l p base t ∧ BodyReplay base (link s) t (invokeTrace l base) u ∧ DecodeSite desc p base s u := by
  let a := advanceData t (sitePC base 50) .x17 12288#64
  let b := advanceData a (sitePC base 51) .x17 13536#64
  let c := advanceData b (sitePC base 52) .x11 l.decoder.base
  let d := advanceData c (sitePC base 53) .x5 5#64
  let e := advanceData d (sitePC base 54) .x5 10240#64
  let f := storedWord p base 54 e l.decoder.base 10240#64
  let g := advanceData f (sitePC base 56) .x10 l.record.base
  let j := advanceData g (sitePC base 57) .x17 4096#64
  let k := advanceData j (sitePC base 58) .x17 2264#64
  let z := advanceData k (sitePC base 59) .x12 l.output.base
  let u := called z (childPC base .decode) (sitePC base 60)
  have kt := ScratchFrame.initial l post.live
  have ka : ScratchFrame l p s t a := kt.advance _ _ _ rfl
  have kb : ScratchFrame l p s t b := ka.advance _ _ _ rfl
  have kc : ScratchFrame l p s t c := kb.advance _ _ _ rfl
  have kd : ScratchFrame l p s t d := kc.advance _ _ _ rfl
  have ke : ScratchFrame l p s t e := kd.advance _ _ _ rfl
  have before := ke.putReg .nextPC (fallPC base 54) rfl
  have kf : ScratchFrame l p s t f := (before.patch loan 10240#64).putReg .PC _ rfl
  have kg : ScratchFrame l p s t g := kf.advance _ _ _ rfl
  have kj : ScratchFrame l p s t j := kg.advance _ _ _ rfl
  have kk : ScratchFrame l p s t k := kj.advance _ _ _ rfl
  have kz : ScratchFrame l p s t z := kk.advance _ _ _ rfl
  have ku : ScratchFrame l p s t u := ((kz.putReg .nextPC _ rfl).putReg .x1 _ rfl).putReg .PC _ rfl
  have r49 := load_upper (kt.ready loan post) 49 50 post.pc 12288#64 (fun _ => rfl) rfl rfl
  have r50 : BodyReplay base (link s) a [mark base 50] b := by
    have x : a.regs.get? .x17 = some 12288#64 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (ka.ready loan post) 50 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 1248 12288 rfl x
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  have wb : b.regs.get? .x26 = some l.workspace.base := by
    unfold b a
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact post.work
  have r51 : BodyReplay base (link s) b [mark base 51] c := by
    have x : b.regs.get? .x17 = some 13536#64 := advance_value _ _ _ _ (by decide)
    have run := add_registers (kb.ready loan post) 51 (read_put _ _ _) (.Regidx 17) (.Regidx 26)
      (.Regidx 11) l.workspace.base 13536 rfl wb x
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have r52 : BodyReplay base (link s) c [mark base 52] d := by
    have run := add_register_immediate (kc.ready loan post) 52 (read_put _ _ _)
      (.Regidx 0) (.Regidx 5) 5 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have r53 := capacity_shift (kd.ready loan post) (read_put _ _ _) (advance_value _ _ _ _ (by decide))
  have scratch : e.regs.get? .x11 = some l.decoder.base := by
    unfold e d c
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have r54 : BodyReplay base (link s) e [observe (sitePC base 54) (siteAt 54) l.decoder.base] f := by
    have x : e.regs.get? .x5 = some 10240#64 := advance_value _ _ _ _ (by decide)
    have eq : l.decoder.base + (0 : BitVec 12).signExtend 64 = l.decoder.base := BitVec.add_zero _
    have run := store_dword (ke.ready loan post) 54 (read_put _ _ _) (.Regidx 5) (.Regidx 11)
      0 l.decoder.base 10240#64 rfl scratch x (by rw [eq]; exact loan.write _ before.live)
      (by rw [eq]; exact (Layout.aligned loan.valid).2.2.2.2.1)
    have addr : effectiveAddress e (siteAt 54) = l.decoder.base := by
      change (e.regs.get? .x11).getD 0 + (0 : BitVec 12).signExtend 64 = _
      rw [scratch]; exact eq
    dsimp only at run
    rw [observed,addr,eq] at run
    exact run
  have record : f.regs.get? .x20 = some l.record.base := by
    unfold f e d c b a
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact post.record
  have r55 : BodyReplay base (link s) f [mark base 55] g := by
    have run := move_register (kf.ready loan post) 55 (store_pc p base 54 55 _ _ _ rfl)
      (.Regidx 20) (.Regidx 10) l.record.base rfl record
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have r56 := load_upper (kg.ready loan post) 56 57 (read_put _ _ _) 4096#64 (fun _ => rfl) rfl rfl
  have r57 : BodyReplay base (link s) j [mark base 57] k := by
    have x : j.regs.get? .x17 = some 4096#64 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (kj.ready loan post) 57 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096 rfl x
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have wk : k.regs.get? .x26 = some l.workspace.base := by
    unfold k j g f e d c
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact post.work
  have r58 : BodyReplay base (link s) k [mark base 58] z := by
    have x : k.regs.get? .x17 = some 2264#64 := advance_value _ _ _ _ (by decide)
    have run := add_registers (kk.ready loan post) 58 (read_put _ _ _) (.Regidx 17) (.Regidx 26)
      (.Regidx 12) l.workspace.base 2264 rfl wk x
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have r59 : BodyReplay base (link s) z [mark base 59] u :=
    call (kz.ready loan post) 59 60 (read_put _ _ _) .decode (-12312) rfl rfl rfl loan.aligned
      ((kz.putReg .nextPC _ rfl).ready loan post).compressed
  have path := r49.append (r50.append (r51.append (r52.append (r53.append (r54.append
    (r55.append (r56.append (r57.append (r58.append r59)))))))))
  have bytes : RecordAt (recordView l (view p u).byteAt) desc.wire := by
    apply record_preserved post.bytes loan.valid small
    intro addr inside
    exact congrArg (fun opt : Option (BitVec 8) => opt.getD 0)
      (ku.outside (p.physical addr) (fun b hit => loan.apart addr b inside hit))
  have capacity : mappedBytes (view p u) l.decoder.base 8 = 10240#64 :=
    patched_word p (put e .nextPC (fallPC base 54)) _ _ loan.contiguous
  have dz : Extends t z := by
    have de : Extends t e :=
      (((((Extends.refl t).advance _ .x17 _).advance _ .x17 _).advance _ .x11 _).advance _ .x5 _).advance _ .x5 _
    have df : Extends t f := ((de.putReg .nextPC _).patch _ _).putReg .PC _
    exact (((df.advance _ .x10 _).advance _ .x17 _).advance _ .x17 _).advance _ .x12 _
  have dom : Extends s u := by
    have du : Extends t u := ((dz.putReg .nextPC _).putReg .x1 _).putReg .PC _
    refine Extends.after_copy post.domain du ⟨_,read_put _ _ _⟩
      ⟨_,(read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))⟩
      ⟨10240#64,?_⟩ ⟨l.record.base,?_⟩ ⟨l.decoder.base,?_⟩ ⟨l.output.base,?_⟩
    all_goals
      unfold u called z k j g f e d c b a
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      repeat first
        | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
        | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
  refine ⟨u,rfl,path,dom,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ku.live,?_,?_,?_,?_,?_,?_,?_,?_,bytes,capacity,
    fun addr away out => (ku.outside addr out).trans (post.frame addr away)⟩
  all_goals
    unfold u called z k j g f e d c b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals first | exact post.request | exact post.lookup | exact post.sp | exact post.record | exact post.work | exact advance_value _ _ _ _ (by decide)

end Discv5.NodesRecord.RISCV64
