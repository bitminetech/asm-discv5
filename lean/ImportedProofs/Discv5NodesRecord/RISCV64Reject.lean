import ImportedProofs.Discv5NodesRecord.RISCV64DecoderRun
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordDecision

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

theorem DecodeResume.retained (resume : DecodeResume d p base s u) (v : l.Valid) :
    Retained l p base s u := by
  constructor
  intro addr outer
  apply resume.frame
  · exact fun a hit eq => (outer a eq).record v hit
  · rintro ⟨a,hit,eq⟩
    have away := outer a eq
    exact hit.elim (away.scratch v) (fun h => h.elim (away.output v) away.decoder)

theorem DecodeResume.reject (resume : DecodeResume d p base s u) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {status : Address} (reg : u.regs.get? .x10 = some status)
    (bad : status ≠ 0#64) :
    (∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
    ∃ t, BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t ∧ Live p s t ∧ t.mem = u.mem ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = u.regs.get? .x10 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) := by
  have keep := resume.retained v
  obtain ⟨result,got,decoded⟩ := resume.result
  rw [reg] at got
  obtain rfl := Option.some.inj got
  have ready (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) : Ready p t base (link s) :=
    h.ready (after_local resume.live kept mem) (image_same (keep.image h loan) mem)
  obtain ⟨path,kept,pc⟩ := select_run ready resume.pc reg
  rw [statusTarget,if_neg bad] at pc
  have restore : Retained l p base s (selectedStatus base status u) := ⟨keep.cells⟩
  have spAt : (selectedStatus base status u).regs.get? .x2 = some l.childSP := by
    rw [selectedStatus,branchState,read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),resume.sp]
  obtain ⟨t,tail,live,mem,ret,value,sp,saved⟩ :=
    resume_exit h loan restore pc (after_local resume.live kept rfl) spAt
  rw [selectedStatus,branchState,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at value
  exact ⟨fun _ => Descriptor.rejected (d := d) (decoded.skip bad),
    t,path.append tail,live,mem,ret,value,sp,saved⟩

end Discv5.NodesRecord.RISCV64
