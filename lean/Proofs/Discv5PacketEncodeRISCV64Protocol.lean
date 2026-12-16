import Proofs.Discv5PacketEncodeRISCV64Resume

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeFind.RISCV64 (executeScalar)

def addressStep (s : Machine) (base : Address) :=
  advanceData s (base+148#64) .x11 (base+144#64)

def addressReady (s : Machine) (base : Address) :=
  advanceData (addressStep s base) (base+152#64) .x11 (base+536#64)

def protocolArgs (s : Machine) (base : Address) :=
  advanceData (addressReady s base) (base+154#64) .x12 6#64

def protocolTrace (linked : LinkedImage) (s : Machine) (base : Address) : List (Machine × Site) :=
  [(s,siteAt linked 52),(addressStep s base,siteAt linked 53),(addressReady s base,siteAt linked 54)]

theorem protocol_path (region : ∀ t, Filling s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 52)) :
    let t := protocolArgs s base
    BodyReplay linked base stop s (protocolTrace linked s base) t ∧
    t.regs.get? .PC = some (sitePC linked base 55) ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧
    t.regs.get? .x11 = some (base + BitVec.ofNat 64 protocolOffset) ∧
    t.regs.get? .x12 = some 6#64 ∧ Filling s t := by
  let a := addressStep s base
  let b := addressReady s base
  have fa : Filling s a := .src .start _ _
  have fb : Filling s b := .src fa _ _
  have first : BodyReplay linked base stop s [(s,siteAt linked 52)] a := by
    let prepared := put s .nextPC (fallPC linked base 52)
    have ph : prepared.regs.get? .PC = some (base+144#64) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have op : (siteAt linked 52).scalar = .UTYPE (0,.Regidx 11,.AUIPC) := rfl
    have update : (executeScalar (siteAt linked 52).scalar).run prepared =
        .ok (.Retire_Success ()) (put prepared .x11 (base+144#64)) := by
      rw [op]
      simp only [executeScalar,execute_UTYPE,get_arch_pc,run_read _ .PC _ ph,run_bind,run_pure,
        show sign_extend (m := 64) ((0 : BitVec 20) +++ 0#12) = (0 : BitVec 64) from rfl]
      rw [show base + 144#64 + (0 : Address) = base + 144#64 by simp]
      rfl
    have next : (put prepared .x11 (base+144#64)).regs.get? .nextPC = some (fallPC linked base 52) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region s .start) 52 pc update next
    unfold prepared at run
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have second : BodyReplay linked base stop a [(a,siteAt linked 53)] b := by
    have input : a.regs.get? .x11 = some (base+144#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (region a fa) 53 (read_put _ _ _) (.Regidx 11) (.Regidx 11)
      392 (base+144#64) rfl input
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc,BitVec.add_assoc] at run
    exact run
  have last := add_register_immediate (region b fb) 54 (read_put _ _ _) (.Regidx 0) (.Regidx 12)
    6 0 rfl rfl
  rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at last
  refine ⟨first.append (second.append last),read_put _ _ _,?_,?_,?_,.count fb _ _⟩
  all_goals
    simp [protocolArgs,addressReady,addressStep,advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
