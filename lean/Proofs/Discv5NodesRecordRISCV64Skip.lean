import Proofs.Discv5NodesRecordRISCV64Header

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 45000
set_option maxHeartbeats 4800000

def prefixTrace (l : Layout) (s : Machine) (base : Address) : List Access :=
  (observed s base (siteAt 0) :: spillTrace s base 13) ++ guardTrace base l.item.base

def checked (l : Layout) (p : Placement) (s : Machine) (base : Address) :=
  guarded (pushState p s base 13) base l.workspace.base l.item.base l.request.base l.lookup l.tag

variable {l : Layout} {p : Placement} {s : Machine} {base : Address}

theorem guard_preserves (u : Machine) (base work item request lookup kind : Address) :
    let t := guarded u base work item request lookup kind
    t.mem = u.mem ∧ t.regs.get? .x2 = u.regs.get? .x2 ∧ t.regs.get? .x10 = u.regs.get? .x10 := by
  intro t
  refine ⟨rfl,?_,?_⟩
  all_goals
    unfold t guarded guardMoves guardCompare branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]

theorem after_guard (v : l.Valid) (h : HeaderEntry l p s base) :
    let t := checked l p s base
    BodyReplay base (link s) s (prefixTrace l s base) t ∧ Live p s t ∧
    t.regs.get? .PC = some (sitePC base (guardTarget l.tag)) ∧
    t.regs.get? .x2 = some (stack s).base ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.mem = (pushState p s base 13).mem ∧ ImageMapped (view p t) base linkedBytes := by
  intro t
  let u := pushState p s base 13
  obtain ⟨run,frame⟩ := setup h.save
  obtain ⟨pc,sp,_,x10,x11⟩ := setup_cursor p s base
  have live : Live p s u := ⟨widen frame.stable.1,frame.stable.2⟩
  have loaded := (ready_after_save h.save frame).loaded
  have length := h.kind_after v frame
  obtain ⟨path,kept,next⟩ := guard_run (s := u) (p := p) (base := base) (stop := link s)
    (fun _ k m => h.ready (after_local live k m) (image_same loaded m))
    (fun _ k m => h.read v (after_local live k m)) pc (x10.trans h.work) (x11.trans h.item)
      ((push_preserves p s base .x12 (by decide) (by decide) (by decide) 13).trans h.request)
      ((push_preserves p s base .x13 (by decide) (by decide) (by decide) 13).trans h.lookup) length
  obtain ⟨mem,sp',arg⟩ := guard_preserves u base l.workspace.base l.item.base l.request.base l.lookup l.tag
  exact ⟨run.append path,after_local live kept mem,next,sp'.trans sp,arg.trans x10,mem,image_same loaded mem⟩

theorem skip (v : l.Valid) (h : HeaderEntry l p s base) {b : ByteArray} (isBytes : l.descriptor = .bytes b) :
    (∀ dec ver input, NodesRecord.reference dec ver input l.descriptor = ignored input) ∧
    ∃ t, BodyReplay base (link s) s (prefixTrace l s base ++ exitTrace s base) t ∧
      Live p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      (∀ physical, ¬OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      (prefixTrace l s base ++ exitTrace s base).length = 36 := by
  obtain ⟨big,ignored⟩ := Layout.bytes_case b isBytes
  obtain ⟨run,live,pc,sp,value,mem,loaded⟩ := after_guard v h
  rw [guardTarget,if_pos big] at pc
  have post := h.restore live loaded (fun _ _ => by rw [mem])
  obtain ⟨t,last,frame,unchanged,ret,x10,x2,regs⟩ := finish h.save post pc sp
  refine ⟨ignored,t,run.append last,after_restore live frame.stable,ret,x10.trans value,
    x2,regs,?_,rfl⟩
  intro physical outside
  rw [unchanged,mem]
  exact (setup h.save).2.outside physical outside

end Discv5.NodesRecord.RISCV64
