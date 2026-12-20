import ImportedProofs.Secp256k1Sign.RecordLocalCallsRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Discv5.RLPBytes.RISCV64 (dataBytes input output result pointer source inputValue link textRegion
  LinuxBoundary)

theorem HelperPlatform.sig_loan (h : HelperPlatform layout p l state work initial entered)
    (ready : Ready layout p l initial entered s m) {sig : ByteArray}
    (pos : SignaturePosition work x sig m s.mem) :
    LinuxBoundary p m (textRegion (signaturePC l)) (input m) (output p m) := by
  have bytes : dataBytes p m = sig.data.toList.map UInt8.toBitVec := by
    rw [dataBytes,pos.ptr,pos.size,show (64#64).toNat = 64 from rfl,octets_read p m s.mem _ _,pos.ready.raw]
    intro j fit
    let addr := work + 1712 + BitVec.ofNat 64 j
    have read := (sig_geometry h.os.toSpace pos.ready.fits).1
    have inside := h.seen addr (read.contained _ (offset_in read.valid fit))
    change (m.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [h.os.mapping]
    exact ready.view.ram _ inside
  have dest : output p m = ⟨sigStart work x,66⟩ := by
    change (⟨pointer m,(result p m).length⟩ : Region) = _
    rw [pos.cursor,result,bytes]
    exact congrArg (fun n => (⟨sigStart work x,n⟩ : Region)) pos.ready.size
  apply restrict_field (h.sigRAM _ ready.sys ready.ram)
  · rw [input,pos.ptr,pos.size]
    exact ⟨(sig_geometry h.os.toSpace pos.ready.fits).1.valid,fun _ a => a⟩
  · rw [dest]
    have room := h.os.workValid
    have valid : (work+1808).toNat + 304 ≤ 2^64 := by
      rw [show (1808 : Addr) = BitVec.ofNat 64 1808 from rfl,offset_nat (by omega)]
      omega
    have bound := (Envelope.record.bounds pos.ready.fits).2.2.1
    exact window_slice (start := (Envelope.record.bytes (payload x).length).length) valid
      (by omega) (by omega)

theorem signature_site (l : LinkLayout) :
    (signaturePC l).toNat % 4 = 0 ∧ (textRegion (signaturePC l)).Valid ∧
    (linkedAddress l + 0xd0).toNat % 2 = 0 ∧
    ¬(textRegion (signaturePC l)).Contains (linkedAddress l + 0xd0) := by
  cases l <;> simp only [Region.Valid,Region.Contains] <;> decide +kernel

theorem HelperPlatform.signature (h : HelperPlatform layout p l state work initial entered)
    (code : CallerCode l t) (pc : t.pc = linkedAddress l + 0xc4) (top : t.reg 2 + 112 = work)
    (ready : Ready layout p l initial entered (signatureCall l t) m) {sig : ByteArray}
    (pos : SignaturePosition work x sig m (signatureCall l t).mem) :
    SignatureWindow layout p (signaturePC l) state work m := by
  obtain ⟨dst,src,len,back,sp⟩ := ready.registers
  obtain ⟨_,ip,_,stack,_⟩ := signature_args code pc
  have ra : (signatureCall l t).reg 1 = (execute signatureArgs t).pc + 4 := by
    simp (config := {decide := true}) [signatureCall,entryState,CPU.advance,CPU.put,CPU.reg]
  have r2 : (signatureCall l t).reg 2 = (execute signatureArgs t).reg 2 := by
    simp (config := {decide := true}) [signatureCall,entryState,CPU.advance,CPU.put,CPU.reg]
  have ret : link m = linkedAddress l + 0xd0 := by rw [link,back,ra,ip,BitVec.add_assoc];rfl
  rw [r2,stack,show t.reg 2 = work - 112 by bv_omega] at sp
  obtain ⟨aligned,valid,even,off⟩ := signature_site l
  refine ⟨h.os.toSpace,ready.view.regs.pc,aligned,valid,?_,h.os.mapping,h.seen,h.os.exclusive,
    ?_,?_,?_,⟨_,sp,h.os.aligned⟩,?_,ret.symm ▸ even,ret.symm ▸ off,ret.symm ▸ h.sigExec,
    h.sig_loan ready pos⟩
  · rw [(helper_sites l .record).2.2.2];exact ready.bytes
  · rw [pointer,dst];rfl
  · rw [source,src];rfl
  · rw [inputValue,len];rfl
  · rw [link,back];rfl

end Discv5.RecordBuild.RISCV64
