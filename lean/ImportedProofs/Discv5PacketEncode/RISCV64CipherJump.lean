import ImportedProofs.Discv5PacketEncode.RISCV64CipherPublic
import ImportedProofs.Discv5PacketEncode.Segments
import Proofs.Discv5PacketEncodeRISCV64CryptoArgs
import Proofs.Discv5PacketEncodeRISCV64Resume

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 700000

open Crypto.RISCV64.SailPort (RegistersAgree readGpr)

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}
variable {l : Layout} {f : Discv5.PacketEncode.Frame}

private theorem moved2 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x2 = some (cpu.reg 2#5) := by
  have read := view.gprs 2#5
  have atReg (m : Machine) : readGpr m 2#5 = m.regs.get? .x2 := by
    change Option.map id (m.regs.get? .x2) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem moved1 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    some ret = some (cpu.reg 1#5) := by
  have read := view.gprs 1#5
  have atReg (m : Machine) : readGpr m 1#5 = m.regs.get? .x1 := by
    change Option.map id (m.regs.get? .x1) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put] at read
  exact read

private theorem moved10 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x10 = some (cpu.reg 10#5) := by
  have read := view.gprs 10#5
  have atReg (m : Machine) : readGpr m 10#5 = m.regs.get? .x10 := by
    change Option.map id (m.regs.get? .x10) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem moved11 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x11 = some (cpu.reg 11#5) := by
  have read := view.gprs 11#5
  have atReg (m : Machine) : readGpr m 11#5 = m.regs.get? .x11 := by
    change Option.map id (m.regs.get? .x11) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem moved12 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x12 = some (cpu.reg 12#5) := by
  have read := view.gprs 12#5
  have atReg (m : Machine) : readGpr m 12#5 = m.regs.get? .x12 := by
    change Option.map id (m.regs.get? .x12) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem moved13 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x13 = some (cpu.reg 13#5) := by
  have read := view.gprs 13#5
  have atReg (m : Machine) : readGpr m 13#5 = m.regs.get? .x13 := by
    change Option.map id (m.regs.get? .x13) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem moved14 {cpu : Crypto.RISCV64.CPU} {dst ret : Address}
    (view : RegistersAgree (dispatchTo s dst ret) cpu) :
    s.regs.get? .x14 = some (cpu.reg 14#5) := by
  have read := view.gprs 14#5
  have atReg (m : Machine) : readGpr m 14#5 = m.regs.get? .x14 := by
    change Option.map id (m.regs.get? .x14) = _
    simp
  rw [atReg,dispatchTo,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)] at read
  exact read

private theorem ctr_registers {dst ret : Address} (arch : f.isa = .riscv64)
    (sp : s.regs.get? .x2 = some f.workingSP)
    (a0 : s.regs.get? .x10 = some l.dest)
    (a1 : s.regs.get? .x11 = some l.head)
    (a2 : s.regs.get? .x12 = some (f.workingSP + 112#64))
    (a3 : s.regs.get? .x13 = some (f.workingSP + 632#64)) :
    ∀ cpu, RegistersAgree (dispatchTo s dst ret) cpu → cpu.pc = dst ∧
      MaskSite l f ret cpu := by
  intro cpu view
  have bias : f.listBias = 112 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨Option.some.inj (view.pc.symm.trans (read_put (put (put s .nextPC dst) .x1 ret) .PC dst)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · have read := moved2 view
    rw [full]
    exact Option.some.inj (read.symm.trans sp)
  · have read := moved1 view
    exact Option.some.inj (read.symm)
  · have read := moved10 view
    exact Option.some.inj (read.symm.trans a0)
  · have read := moved11 view
    exact Option.some.inj (read.symm.trans a1)
  · have read := moved12 view
    rw [f.list_addresses.1,bias]
    exact Option.some.inj (read.symm.trans a2)
  · have read := moved13 view
    rw [f.list_addresses.2.1,bias]
    exact Option.some.inj (read.symm.trans a3)

private theorem dispatch_mem (t : Machine) (dst ret : Address) :
    (dispatchTo t dst ret).mem = t.mem := rfl

theorem ctr_jump (arch : f.isa = .riscv64)
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 121))
    (get_dest : s.regs.get? .x18 = some l.dest)
    (get_head : s.regs.get? .x9 = some l.head)
    (get_sp : s.regs.get? .x2 = some f.workingSP)
    (aligned : Sail.BitVec.access (Transfer.ctr.target linked base) 0 = 0#1)
    (zca : let t := ctrArgs s base l.dest l.head f.workingSP
      let u := put t .nextPC (fallPC linked base Transfer.ctr.site)
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    let t := ctrArgs s base l.dest l.head f.workingSP
    let child := dispatchTo t (Transfer.ctr.target linked base) (sitePC linked base Transfer.ctr.resume)
    BodyReplay linked base stop s (ctrTrace linked s base l.dest l.head f.workingSP) t ∧
    BodyReplay linked base stop t [(t, siteAt linked Transfer.ctr.site)] child ∧
    child.mem = s.mem ∧ Preparing s t ∧
    ∀ cpu, RegistersAgree child cpu → cpu.pc = Transfer.ctr.target linked base ∧
      MaskSite l f (sitePC linked base Transfer.ctr.resume) cpu := by
  let t := ctrArgs s base l.dest l.head f.workingSP
  have path := ctr_path (linked := linked) (base := base) (s := s) (stop := stop) (p := p)
    (head := l.head) (sp := f.workingSP) (dest := l.dest)
    region pc get_dest get_head get_sp
  have held : Preparing s t := path.2.2.2.2.2.2.2
  have jump := transfer_path (s := t) .ctr (region t held) path.2.1 aligned zca
  have sp := (held.keeps .x2 (by decide)).trans get_sp
  have moved := ctr_registers (l := l) (f := f) (s := t)
    (dst := Transfer.ctr.target linked base) (ret := sitePC linked base Transfer.ctr.resume)
    arch sp path.2.2.1 path.2.2.2.1 path.2.2.2.2.1 path.2.2.2.2.2.1
  exact ⟨path.1,jump,(dispatch_mem t _ _).trans path.2.2.2.2.2.2.1,held,moved⟩


private theorem gcm_registers {dst ret : Address} (arch : f.isa = .riscv64)
    (sp : s.regs.get? .x2 = some f.workingSP)
    (a0 : s.regs.get? .x10 = some l.key)
    (a1 : s.regs.get? .x11 = some (l.head + 16#64))
    (a2 : s.regs.get? .x12 = some l.message.base)
    (a3 : s.regs.get? .x13 = some (l.head + 528#64))
    (a4 : s.regs.get? .x14 = some (f.workingSP + 1152#64)) :
    ∀ cpu, RegistersAgree (dispatchTo s dst ret) cpu → cpu.pc = dst ∧
      SealSite l f ret cpu := by
  intro cpu view
  have bias : f.listBias = 112 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨Option.some.inj (view.pc.symm.trans (read_put (put (put s .nextPC dst) .x1 ret) .PC dst)),⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have read := moved2 view
    rw [full]
    exact Option.some.inj (read.symm.trans sp)
  · have read := moved1 view
    exact Option.some.inj (read.symm)
  · have read := moved10 view
    exact Option.some.inj (read.symm.trans a0)
  · have read := moved11 view
    exact Option.some.inj (read.symm.trans a1)
  · have read := moved12 view
    exact Option.some.inj (read.symm.trans a2)
  · have read := moved13 view
    exact Option.some.inj (read.symm.trans a3)
  · have read := moved14 view
    rw [f.list_addresses.2.2.1,bias]
    exact Option.some.inj (read.symm.trans a4)

theorem gcm_jump (arch : f.isa = .riscv64)
    (region : ∀ t, Preparing s t → Ready linked p t base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 145))
    (get_key : s.regs.get? .x19 = some l.key)
    (get_head : s.regs.get? .x9 = some l.head)
    (get_msg : s.regs.get? .x20 = some l.message.base)
    (get_sp : s.regs.get? .x2 = some f.workingSP)
    (aligned : Sail.BitVec.access (Transfer.gcm.target linked base) 0 = 0#1)
    (zca : let t := gcmArgs s base l.key l.head l.message.base f.workingSP
      let u := put t .nextPC (fallPC linked base Transfer.gcm.site)
      (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    let t := gcmArgs s base l.key l.head l.message.base f.workingSP
    let child := dispatchTo t (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume)
    BodyReplay linked base stop s (gcmTrace linked s base l.key l.head l.message.base) t ∧
    BodyReplay linked base stop t [(t, siteAt linked Transfer.gcm.site)] child ∧
    child.mem = s.mem ∧ Preparing s t ∧
    ∀ cpu, RegistersAgree child cpu → cpu.pc = Transfer.gcm.target linked base ∧
      SealSite l f (sitePC linked base Transfer.gcm.resume) cpu := by
  let t := gcmArgs s base l.key l.head l.message.base f.workingSP
  have path := gcm_path (linked := linked) (base := base) (s := s) (stop := stop) (p := p)
    (head := l.head) (sp := f.workingSP) (key := l.key) (msg := l.message.base)
    region pc get_key get_head get_msg get_sp
  have held : Preparing s t := path.2.2.2.2.2.2.2.2
  have jump := transfer_path (s := t) .gcm (region t held) path.2.1 aligned zca
  have sp := (held.keeps .x2 (by decide)).trans get_sp
  have moved := gcm_registers (l := l) (f := f) (s := t)
    (dst := Transfer.gcm.target linked base) (ret := sitePC linked base Transfer.gcm.resume)
    arch sp path.2.2.1 path.2.2.2.1 path.2.2.2.2.1 path.2.2.2.2.2.1 path.2.2.2.2.2.2.1
  exact ⟨path.1,jump,(dispatch_mem t _ _).trans path.2.2.2.2.2.2.2.1,held,moved⟩

end Discv5.PacketEncode.RISCV64
