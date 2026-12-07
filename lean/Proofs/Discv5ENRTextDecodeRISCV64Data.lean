import Proofs.Discv5ENRTextDecodeRISCV64Ingress

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

structure ReadBoundary (p : Placement) (s : Machine) (address : Address) (width : Nat) : Prop where
  ordinary : ReadAt (codeView p s) s address (p.physical address) width (.Load .Data)
  user : s.regs.get? .cur_privilege = some .User
  status : ∃ mstatus mode, s.regs.get? .mstatus = some mstatus ∧ _get_Mstatus_MPRV mstatus = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
    .ok (.Virtaddr address) s

theorem loadWord_from_grant {p : Placement} {s : Machine} {a orig : Address}
    (grant : ReadBoundary p s a 8) (r : GPR) (off : Address) (source : r.get s = some orig)
    (addr : orig+off = a) (aligned : a.toNat % 8 = 0) :
    (vmem_read r.index off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (codeView p s) a 8)) s := by
  obtain ⟨status,mode,known,mprv,translation⟩ := grant.status
  exact word_read r.index off orig (GPR.run_get s r orig source) addr grant.unmasked
    status mode known mprv grant.user translation aligned grant.ordinary.ordinary

theorem loadByte_from_grant {p : Placement} {s : Machine} {a orig : Address}
    (grant : ReadBoundary p s a 1) (r : GPR) (off : Address) (source : r.get s = some orig)
    (addr : orig+off = a) :
    (vmem_read r.index off 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((codeView p s).byteAt a)) s := by
  obtain ⟨status,mode,known,mprv,translation⟩ := grant.status
  exact byte_read r.index off orig (GPR.run_get s r orig source) addr grant.unmasked
    status mode known mprv grant.user translation grant.ordinary.ordinary

theorem byte_load_at {p : Placement} {s : Machine} {base : Address} (i : Fin 121) (src dst : GPR)
    (imm : BitVec 12) (value : BitVec 8) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .LOAD (imm,src.index,dst.index,true,1))
    (read : let staged := put s .nextPC (sitePC base i+BitVec.ofNat 64 (siteAt i).encoding.width)
      (vmem_read src.index (imm.signExtend 64) 1 (.Load .Data) false false false).run staged =
      .ok (.Ok value) staged) :
    let next := sitePC base i+BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (value.zeroExtend 64)) .PC next) := by
  intro next
  let staged := put s .nextPC next
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (dst.set staged (value.zeroExtend 64)) := by
    rw [opcode]
    exact execute_byte_load imm src.index dst.index value read (GPR.run_set staged dst (value.zeroExtend 64))
  have target : (dst.set staged (value.zeroExtend 64)).regs.get? .nextPC = some next :=
    (GPR.set_next staged dst _).trans (read_put _ _ _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect target

end Discv5.ENRTextDecode.RISCV64
