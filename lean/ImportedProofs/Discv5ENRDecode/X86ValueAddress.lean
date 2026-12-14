import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86ValueGuard

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

def selectValue (t : Cpu) := addReg (stride t .rcx) .rcx .r14 3

def scaleField (t : Cpu) : Cpu :=
  let x := t.regs.get .r10
  let c := t.oracle.cursor
  {t with
    regs := t.regs.set .r10 (Value.imulPair .q x 24).1
    flags := Flags.mulFlags (Value.imulOverflow .q x 24) (t.oracle.bits c) (t.oracle.bits (c + 1))
      (t.oracle.bits (c + 2)) (t.oracle.bits (c + 3)) t.flags
    oracle := {t.oracle with cursor := c + 4}, rip := t.rip + 4#64}

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem scale_step (t : Cpu) (live : t.ms = none) :
    step Special.field.operation.instr t = scaleField t := by
  rw [Special.operation, Extra.instr, step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q]
  rfl

theorem scale_field (x : Val) (bound : x.toNat < 128) :
    (Value.imulPair .q x 24).1 = BitVec.ofNat 64 (24 * x.toNat) := by
  have small : ∀ i : Fin 128, (Value.imulPair .q (BitVec.ofNat 64 i.val) 24).1 =
      BitVec.ofNat 64 (24 * i.val) := by decide +kernel
  simpa using small ⟨x.toNat, bound⟩

def addressEvents (base : Val) :=
  ([(base + 444#64, Extra.stride.instr, ([] : List Crypto.ARM64.Imported.DataAccess))] ++
    blockEvents base .at448 {}) ++ [(base + 451#64, Extra.scale.instr, [])]

theorem ScanState.address (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 444#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (j : Nat)
    (cursor : t.regs.get .rcx = BitVec.ofNat 64 j) (bound : (t.regs.get .r10).toNat < 128) :
    ∃ seen, Limited 16 (family base layout) a t seen (scaleField (selectValue t)) ∧
      seen = addressEvents base ∧ ScanState s (scaleField (selectValue t)) a off wire rows ∧
      (scaleField (selectValue t)).rip = base + 455#64 ∧
      (scaleField (selectValue t)).regs.get .rcx = rowPtr s j ∧
      (scaleField (selectValue t)).regs.get .r10 = BitVec.ofNat 64 (24 * (t.regs.get .r10).toNat) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  have first := Special.valueRow.replay pc r.regs.live image code (by simp [Special.operation, Extra.data])
  rw [show step Special.valueRow.operation.instr t = stride t .rcx from stride_step t .rcx r.regs.live] at first
  have next : (stride t .rcx).rip = base + 448#64 := by
    change t.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have add : Run a (stride t .rcx) Block.at448.ops (selectValue t) :=
    run_add a _ .rcx .r14 3 r.regs.live
  have second := add.replay (b := .at448) next (first.keeps_code keep image) code
  have addr : (selectValue t).rip = base + 451#64 := by
    change (stride t .rcx).rip + 3#64 = _
    rw [next, BitVec.add_assoc]; rfl
  have third := Special.field.replay addr add.live ((first.append second).keeps_code keep image) code
    (by simp [Special.operation, Extra.data])
  rw [scale_step _ add.live] at third
  refine ⟨_, ⟨(first.append second).append third, by count_steps⟩, ?_, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_, scale_field _ bound⟩
  · have middle : parentTrace Block.at448.ops (stride t .rcx) = blockEvents base .at448 {} :=
      trace448 r.regs.live rfl next
    rw [pc, middle, addr]; rfl
  · change (selectValue t).rip + 4#64 = _
    rw [addr, BitVec.add_assoc]; rfl
  · change (stride t .rcx).regs.get .rcx + t.regs.get .r14 = _
    rw [stride_value _ _ _ cursor, r.root, BitVec.add_comm, rootAddress, rowPtr,
      BitVec.ofNat_add, BitVec.add_assoc]

end Discv5.ENRDecode.X86_64
