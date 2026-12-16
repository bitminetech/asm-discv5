import Proofs.Discv5PacketEncodeRISCV64Spills

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

variable {linked : LinkedImage} {base stop : Address} {s : Machine}

def input16 (s : Machine) (base head : Address) :=
  advanceData s (base+36#64) .x9 head
def input17 (s : Machine) (base head dest : Address) :=
  advanceData (input16 s base head) (base+38#64) .x18 dest
def input18 (s : Machine) (base head dest key : Address) :=
  advanceData (input17 s base head dest) (base+40#64) .x19 key
def input19 (s : Machine) (base head dest key msg : Address) :=
  advanceData (input18 s base head dest key) (base+42#64) .x20 msg
def input20 (s : Machine) (base head dest key msg out : Address) :=
  advanceData (input19 s base head dest key msg) (base+44#64) .x21 out
def input21 (s : Machine) (base head dest key msg out flag : Address) :=
  advanceData (input20 s base head dest key msg out) (base+48#64) .x22 flag
def inputs (s : Machine) (base head dest key msg out flag : Address) :=
  advanceData (input21 s base head dest key msg out flag) (base+52#64) .x5 32#64

def inputTrace (linked : LinkedImage) (s : Machine) (base head dest key msg out flag : Address) :
    List (Machine × Site) :=
  [(s,siteAt linked 16),
   ((input16 s base head),siteAt linked 17),
   ((input17 s base head dest),siteAt linked 18),
   ((input18 s base head dest key),siteAt linked 19),
   ((input19 s base head dest key msg),siteAt linked 20),
   ((input20 s base head dest key msg out),siteAt linked 21),
   ((input21 s base head dest key msg out flag),siteAt linked 22)]

theorem input_path {p : Placement} {initial : Machine} {head dest key msg out flag : Address}
    (frame : Frame p initial s)
    (region : ∀ t, Frame p initial t → Ready linked p t base stop)
    (readFlag : ∀ t, Frame p initial t → WordRead p t (head+32#64))
    (pc : s.regs.get? .PC = some (sitePC linked base 16))
    (arg0 : s.regs.get? .x10 = some head)
    (arg1 : s.regs.get? .x11 = some dest)
    (arg2 : s.regs.get? .x12 = some key)
    (arg3 : s.regs.get? .x13 = some msg)
    (arg4 : s.regs.get? .x14 = some out)
    (loaded : mappedBytes (view p s) (head+32#64) 8 = flag) :
    let t := inputs s base head dest key msg out flag
    BodyReplay linked base stop s (inputTrace linked s base head dest key msg out flag) t ∧
    t.regs.get? .PC = some (sitePC linked base 23) ∧ Frame p initial t := by
  let a := input16 s base head
  have f0 : Frame p initial a := advance_frame frame _ .x9 _ (by decide)
  let b := input17 s base head dest
  have f1 : Frame p initial b := advance_frame f0 _ .x18 _ (by decide)
  let c := input18 s base head dest key
  have f2 : Frame p initial c := advance_frame f1 _ .x19 _ (by decide)
  let d := input19 s base head dest key msg
  have f3 : Frame p initial d := advance_frame f2 _ .x20 _ (by decide)
  let e := input20 s base head dest key msg out
  have f4 : Frame p initial e := advance_frame f3 _ .x21 _ (by decide)
  let f := input21 s base head dest key msg out flag
  have f5 : Frame p initial f := advance_frame f4 _ .x22 _ (by decide)
  let g := inputs s base head dest key msg out flag
  have f6 : Frame p initial g := advance_frame f5 _ .x5 _ (by decide)
  have e16 : fallPC linked base 16 = base+36#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step0 : BodyReplay linked base stop s [(s,siteAt linked 16)] a := by
    have arg : s.regs.get? .x10 = some head := arg0
    have run := move_register (region s frame) 16 pc (.Regidx 10) (.Regidx 9) head rfl arg
    rw [registerStep,e16] at run
    exact run
  have e17 : fallPC linked base 17 = base+38#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step1 : BodyReplay linked base stop a [(a,siteAt linked 17)] b := by
    have arg : a.regs.get? .x11 = some dest := by
      simp [a,input16,advanceData,read_put_other,arg1]
    have run := move_register (region a f0) 17 (read_put _ _ _) (.Regidx 11) (.Regidx 18) dest rfl arg
    rw [registerStep,e17] at run
    exact run
  have e18 : fallPC linked base 18 = base+40#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step2 : BodyReplay linked base stop b [(b,siteAt linked 18)] c := by
    have arg : b.regs.get? .x12 = some key := by
      simp [b,input17,input16,advanceData,read_put_other,arg2]
    have run := move_register (region b f1) 18 (read_put _ _ _) (.Regidx 12) (.Regidx 19) key rfl arg
    rw [registerStep,e18] at run
    exact run
  have e19 : fallPC linked base 19 = base+42#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step3 : BodyReplay linked base stop c [(c,siteAt linked 19)] d := by
    have arg : c.regs.get? .x13 = some msg := by
      simp [c,input18,input17,input16,advanceData,read_put_other,arg3]
    have run := move_register (region c f2) 19 (read_put _ _ _) (.Regidx 13) (.Regidx 20) msg rfl arg
    rw [registerStep,e19] at run
    exact run
  have e20 : fallPC linked base 20 = base+44#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step4 : BodyReplay linked base stop d [(d,siteAt linked 20)] e := by
    have arg : d.regs.get? .x14 = some out := by
      simp [d,input19,input18,input17,input16,advanceData,read_put_other,arg4]
    have run := move_register (region d f3) 20 (read_put _ _ _) (.Regidx 14) (.Regidx 21) out rfl arg
    rw [registerStep,e20] at run
    exact run
  have e21 : fallPC linked base 21 = base+48#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step5 : BodyReplay linked base stop e [(e,siteAt linked 21)] f := by
    have arg : e.regs.get? .x9 = some head := by
      simp [e,input20,input19,input18,input17,input16,advanceData,read_put_other,read_put]
    have run := load_dword (region e f4) 21 (read_put _ _ _) (.Regidx 9) (.Regidx 22) 32 head
      rfl arg (readFlag _ (f4.put .nextPC _ (by decide)))
    have value : mappedBytes (view p e) (head+(32 : BitVec 12).signExtend 64) 8 = flag := loaded
    dsimp only at run
    rw [value,registerStep,e21] at run
    exact run
  have e22 : fallPC linked base 22 = base+52#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
  have step6 : BodyReplay linked base stop f [(f,siteAt linked 22)] g := by
    have run := add_register_immediate (region f f5) 22 (read_put _ _ _) (.Regidx 0) (.Regidx 5) 32 0#64 rfl rfl
    rw [registerStep,e22] at run
    exact run
  exact ⟨step0.append (step1.append (step2.append (step3.append (step4.append
    (step5.append step6))))),read_put _ _ _,f6⟩

theorem input_abi (s : Machine) (base head dest key msg out flag : Address) :
    let t := inputs s base head dest key msg out flag
    t.regs.get? .x9 = some head ∧
    t.regs.get? .x18 = some dest ∧
    t.regs.get? .x19 = some key ∧
    t.regs.get? .x20 = some msg ∧
    t.regs.get? .x21 = some out ∧
    t.regs.get? .x22 = some flag ∧
    t.regs.get? .x5 = some 32#64 ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧ t.mem = s.mem := by
  simp [inputs,input21,input20,input19,input18,input17,input16,advanceData,read_put_other,read_put]
  rfl

end Discv5.PacketEncode.RISCV64
