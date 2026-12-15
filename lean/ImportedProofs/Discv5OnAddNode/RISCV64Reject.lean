import ImportedProofs.Discv5OnAddNode.RISCV64DecoderRun
import Proofs.Discv5OnAddNodeRISCV64Return

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr pushState OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s u : Machine}

theorem DecodeResume.retained (post : DecodeResume l p base s u) (v : l.Valid) :
    Retained l p base s u := by
  constructor
  intro a outside
  refine post.frame a (fun b r eq => (outside b eq).record v r) ?_
  rintro ⟨b,sc|o|k,eq⟩
  · exact (outside b eq).scratch v sc
  · exact (outside b eq).output v o
  · exact (outside b eq).decoder k

def Away (l : Layout) (p : Placement) (physical : Address) :=
  ∀ b, physical = p.physical b → ¬l.workspace.Contains b ∧ ¬l.stack.Contains b

theorem DecodeResume.outer (post : DecodeResume l p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (a : Address) (away : Away l p a) : u.mem[a.toNat]? = s.mem[a.toNat]? := by
  have k : ¬OwnsPhysical p s a := by
    rintro ⟨b,hit,eq⟩
    have st : stack s = l.saved := by rw [stack,h.sp,Layout.saved,h.target]; rfl
    rw [st] at hit
    exact (away b eq).2 ((Layout.stack_partition v).1.2 b hit)
  refine (post.frame a (fun b r eq => (away b eq).1 ((Layout.record_inside v).2 b r)) ?_).trans
    ((setup h.save).2.outside a k)
  rintro ⟨b,sc|o|st,eq⟩
  · exact (away b eq).1 ((Layout.decoder_inside v).2 b sc)
  · exact (away b eq).1 ((Layout.output_inside v).2 b o)
  · exact (away b eq).2 ((Layout.stack_partition v).2.2.1.2 b st)

theorem DecodeResume.region (post : DecodeResume l p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (loan : ReturnLoad l p base s) (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) :
    Ready p t base (link s) :=
  h.ready ⟨post.live.1.trans kept,post.live.2.trans (.same mem)⟩
    (image_same ((post.retained v).image h loan) mem)

theorem reject (post : DecodeResume l p base s u) (v : l.Valid) (h : HeaderEntry l p s base)
    (loan : ReturnLoad l p base s) (bad : u.regs.get? .x10 ≠ some 0#64) :
    (∀ table, reference decompressKey verifySignature table l.wire = .omit) ∧
    ∃ t, BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t ∧
      Live p s t ∧ t.mem = u.mem ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      (∀ a : Address, Away l p a → t.mem[a.toNat]? = s.mem[a.toNat]?) := by
  obtain ⟨status,reg,result⟩ := post.result
  have nz : status ≠ 0#64 := fun eq => bad (reg.trans (congrArg some eq))
  obtain ⟨path,kept,pc⟩ := select_run (post.region v h loan) post.pc reg
  rw [statusTarget,if_neg nz] at pc
  let t := tested base status u
  have live : Live p s t := ⟨post.live.1.trans kept,post.live.2.trans (.same rfl)⟩
  have keep : Retained l p base s t := ⟨(post.retained v).cells⟩
  have sp : t.regs.get? .x2 = some l.childSP := by
    unfold t tested branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),post.sp]
  obtain ⟨last,run,after,mem,ret,_,restore,regs⟩ := resume_exit h loan keep pc live sp
  have eq : last.mem = u.mem := mem
  exact ⟨result.omit nz,last,path.append run,after,eq,ret,restore,regs,by rw [eq]; exact post.outer v h⟩

end Discv5.OnAddNode.RISCV64
