import ImportedProofs.Discv5HashRISCV64.Setup
import ImportedProofs.Discv5HashRISCV64.Dispatch

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 1000000

def digestListState (s : Machine) (base stack : Address) : Machine :=
  stepReg s (rawSlot base 56) .x10 (stack + 112#64)

def digestArgsState (s : Machine) (base stack digest : Address) : Machine :=
  stepReg (digestListState s base stack) (rawSlot base 58) .x11 digest

theorem replay_digest_args {linked : LinkedImage} {base stack digest : Address} {s : Machine}
    (entry : s.regs.get? .PC = some (rawSlot base 54))
    (sp : s.regs.get? .x2 = some stack) (savedDigest : s.regs.get? .x9 = some digest)
    (before : FetchRights linked base s) (afterList : FetchRights linked base (digestListState s base stack)) :
    LocalReplay linked base s
      [observeSite base s (siteAt linked 25),
       observeSite base (digestListState s base stack) (siteAt linked 26)]
      (digestArgsState s base stack digest) := by
  have listSite : sitePC base (siteAt linked 25) = rawSlot base 54 := by cases linked <;> rfl
  have listFall : fallingPC base (siteAt linked 25) = rawSlot base 56 := by
    have width : (siteAt linked 25).encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, listSite, width, rawSlot, BitVec.add_assoc]; rfl
  have listShape : (siteAt linked 25).scalar = .ITYPE (112, .Regidx 2, .Regidx 10, .ADDI) := by
    cases linked <;> rfl
  have listPath : LocalReplay linked base s [observeSite base s (siteAt linked 25)] (digestListState s base stack) := by
    simpa [digestListState, argumentState, readyState, listFall, Gpr.write, stepReg] using
      write_stack_argument (site_mem linked 25) before (listSite.symm ▸ entry) .x10 112 listShape sp
  have digestSite : sitePC base (siteAt linked 26) = rawSlot base 56 := by cases linked <;> rfl
  have digestFall : fallingPC base (siteAt linked 26) = rawSlot base 58 := by
    have width : (siteAt linked 26).encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, digestSite, width, rawSlot, BitVec.add_assoc]; rfl
  have digestShape : (siteAt linked 26).scalar = .RTYPE (.Regidx 9, .Regidx 0, .Regidx 11, .ADD) := by
    cases linked <;> rfl
  have digestPC : (digestListState s base stack).regs.get? .PC = some (sitePC base (siteAt linked 26)) := by
    rw [digestSite, digestListState, stepReg_pc]
  have saved : Gpr.read (digestListState s base stack) .x9 = some digest := by
    change (stepReg s (rawSlot base 56) .x10 (stack + 112#64)).regs.get? .x9 = some digest
    rw [stepReg_read (by decide) (by decide) (by decide)]
    exact savedDigest
  have movePath : LocalReplay linked base (digestListState s base stack)
      [observeSite base (digestListState s base stack) (siteAt linked 26)] (digestArgsState s base stack digest) := by
    simpa [digestArgsState, argumentState, readyState, digestFall, Gpr.write, stepReg] using
      move_argument (site_mem linked 26) afterList digestPC .x9 .x11 digestShape saved
  exact listPath.append movePath
def shaResume (s : Machine) (base : Address) : Machine :=
  put (put (put s .nextPC (rawSlot base 68)) .nextPC (rawSlot base 72)) .PC (rawSlot base 72)

theorem replay_sha_resume {linked : LinkedImage} {base : Address} {s : Machine}
    (rights : FetchRights linked base s) (entry : s.regs.get? .PC = some (rawSlot base 66))
    (aligned : Sail.BitVec.access (rawSlot base 72) 0 = 0#1)
    (profile : let ready := put s .nextPC (rawSlot base 68)
      (currentlyEnabled .Ext_Zca).run ready = .ok true ready) :
    LocalReplay linked base s [observeSite base s (siteAt linked 29)] (shaResume s base) := by
  let site := siteAt linked 29
  let ready := put s .nextPC (rawSlot base 68)
  have here : sitePC base site = rawSlot base 66 := by cases linked <;> rfl
  have there : fallingPC base site = rawSlot base 68 := by
    have width : site.encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, here, width, rawSlot, BitVec.add_assoc]; rfl
  have shape : site.scalar = .JAL (6, .Regidx 0) := by cases linked <;> rfl
  have readyPC : ready.regs.get? .PC = some (rawSlot base 66) :=
    (read_put_other _ _ _ _ (by decide)).trans entry
  have target : rawSlot base 66 + (sign_extend (m := 64) (6 : BitVec 21)) = rawSlot base 72 := by
    change base + 66#64 + 6#64 = base + 72#64
    rw [BitVec.add_assoc]; rfl
  have pcRead := run_read ready .PC _ readyPC
  have nextRead := run_read ready .nextPC (rawSlot base 68) (read_put _ _ _)
  have jump := Discv5.RISCV64.LinuxRAM.permit_jump ready (rawSlot base 72) aligned profile
  have write : (wX_bits (.Regidx 0) (rawSlot base 68)).run (put ready .nextPC (rawSlot base 72)) =
      .ok () (put ready .nextPC (rawSlot base 72)) := rfl
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) (put ready .nextPC (rawSlot base 72)) := by
    rw [readyState, there, shape]
    change (execute_JAL 6 (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, pcRead, nextRead, target, jump, write, run_pure]
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    change s.regs.get? .PC = some (sitePC base site)
    rwa [here]
  exact local_step (site_mem linked 29) rights pc executed (read_put _ _ _)

end Discv5.Hash.RISCV64
