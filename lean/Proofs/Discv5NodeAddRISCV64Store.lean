import Proofs.Discv5NodeAddRISCV64Data
import Proofs.Discv5NodeAddRISCV64Stack
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement OrdinaryWordWrite patchWord word_regs)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_outside)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc mapped_store_byte store_word_result)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem byte_write {s : Machine} {address physical : Address}
    (w : Discv5.ENREndpoint.RISCV64.OrdinaryWrite s address physical 1) :
    OrdinaryByteWrite s address physical := by
  refine ⟨w.trans,w.permit,?_,w.unmasked,read_byte_single_page _ _,w.mstatus,w.user,w.translationMode⟩
  intro byte
  have fit : physical.toNat < 18446744073709551616 := physical.isLt
  simpa [Discv5.ENREndpoint.RISCV64.writeRAM,patchRAM,Nat.mod_eq_of_lt fit] using w.data byte

theorem Frame.patchByte {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (owns : Writable p s a) (byte : BitVec 8) : Frame p s (patchRAM t (p.physical a) byte) := by
  have ordinary := (entry.platform.writeGrant a owns).2
  have keep : Kept t (patchRAM t (p.physical a) byte) := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
  have metadata : RAMFrame p.ordinary t (patchRAM t (p.physical a) byte) := by
    intro addr denied
    exact patchRAM_outside _ _ _ _ (fun same => denied (BitVec.eq_of_toNat_eq same ▸ ordinary))
  refine ⟨⟨frame.1.1.trans keep,frame.1.2.trans metadata⟩,?_⟩
  intro physical outside
  exact (patchRAM_outside _ _ _ _ (fun same =>
    outside ⟨a,owns,(BitVec.eq_of_toNat_eq same).symm⟩)).trans (frame.2 physical outside)

def storedByte (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (address value : Address) : Machine :=
  put (patchRAM (put s .nextPC (fallPC base i)) (p.physical address) (value.setWidth 8)) .PC (fallPC base i)

theorem store_byte {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, dst, 1))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (owned : Writable p initial (origin + imm.signExtend 64)) :
    let address := origin + imm.signExtend 64
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (storedByte p base i s address value) ∧
    Frame p initial (storedByte p base i s address value) := by
  let address := origin + imm.signExtend 64
  let ready := put s .nextPC (fallPC base i)
  let patched := patchRAM ready (p.physical address) (value.setWidth 8)
  have readyFrame := frame.put .nextPC (fallPC base i) rfl
  have span : SpanOf (Writable p initial) address 1 := by
    intro j fit
    have eq : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owned
  have grant := byte_write (entry.platform.writeRAM ready readyFrame.1 address 1 (.inl rfl) span (Nat.mod_one _))
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 1).run ready = _
    exact mapped_store_byte src dst imm grant ((decodeGPR_put_pc _ _ _).trans based)
      ((decodeGPR_put_pc _ _ _).trans loaded) rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact ⟨retire_at i entry frame atPC effect next, ((readyFrame.patchByte entry owned _).put .PC _ rfl)⟩

def storedWord (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (address value : Address) : Machine :=
  put (patchWord (put s .nextPC (fallPC base i)) (p.physical address) value) .PC (fallPC base i)

theorem store_dword {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (owned : SpanOf (Writable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let address := origin + imm.signExtend 64
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (storedWord p base i s address value) ∧
    Frame p initial (storedWord p base i s address value) := by
  let address := origin + imm.signExtend 64
  let ready := put s .nextPC (fallPC base i)
  let patched := patchWord ready (p.physical address) value
  have readyFrame := frame.put .nextPC (fallPC base i) rfl
  have ram := entry.platform.writeRAM ready readyFrame.1 address 8 (.inr (.inr rfl)) owned aligned
  have grant : OrdinaryWordWrite ready address (p.physical address) :=
    ⟨ram.trans,ram.permit,ram.data,ram.unmasked,ram.mstatus,ram.user,ram.translationMode⟩
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 8).run ready = _
    exact store_word_result src dst imm grant aligned ((decodeGPR_put_pc _ _ _).trans based)
      ((decodeGPR_put_pc _ _ _).trans loaded) rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := by
    unfold patched
    rw [word_regs]
    exact read_put _ _ _
  exact ⟨retire_at i entry frame atPC effect next, ((Frame.patchWord entry readyFrame value owned aligned).put .PC _ rfl)⟩

end Discv5.NodeAdd.RISCV64
