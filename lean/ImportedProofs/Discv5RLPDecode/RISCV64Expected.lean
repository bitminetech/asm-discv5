import ImportedProofs.Discv5RLPDecode.Expected
import ImportedProofs.Discv5ReseedRISCV64.Peer
import RlpProofs.RISCV64.DecodeCheckedTrace
import RlpProofs.RISCV64.NestedGrants

namespace Discv5.RLPDecode.RISCV64User

open LeanRV64D LeanRV64D.Functions
open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Rlp.Baseline (Placement Event SafeTrace)
open Rlp.Layout Rlp.Reference Rlp.RISCV64

/-- CPU and authority premises of the common callable decoder on RV64.
User-mode address translation and physical authority are supplied separately
by the Linux platform. -/
structure Input (i : Invocation) (p : Placement) (a : Authority) (s : CPU) : Prop where
  encoded : ByteListAt s.mem.read8 i.encoded i.offset i.bytes
  sized : Sized s.mem.read8 i.items
  place : p.valid i.call a
  noStack : p.stack.bytes = 0
  noCallerStack : p.callerLink.bytes = 0
  stack : s.reg 2#5 = p.stack.base
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  inputRegister : s.reg 10#5 = i.encoded.base
  tableRegister : s.reg 11#5 = i.items.base
  linkRegister : s.reg 1#5 = p.returnAddress
  linkAligned : p.returnAddress.toNat % 2 = 0
  entryPC : s.pc = Routine.decode.address p.code.base
  baseAligned : p.code.base.toNat % 4 = 0
  image : LinkedImage p.code.base s
  executableOwned : ∀ j < Crypto.Keccak256.byteLength Routine.decode.instructions + 2,
    p.code.Contains (Routine.decode.address p.code.base + BitVec.ofNat 64 j)
  loans : OperandGrants i.call p a s

def applyBatch (m : RegisterMachine) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (batch : List (PeerWrite layout ordinary)) : RegisterMachine :=
  batch.foldl (fun current patch => applyPeer current (some patch)) m

/-- Project just the scalar forms used in the linked decoder. -/
def userProjection (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded.2 with
  | .RTYPE (rhs, lhs, dst, .SUB) =>
    some (.core (.core (.core (.sub (index dst) (index lhs) (index rhs)))))
  | ast => (scalarOp ast).map (fun op => .core (.core (.core (.scalar ⟨op, decoded.1⟩))))

/-- Each trace row records the observation for the instruction actually
decoded and retired by Sail. A peer may make any finite number of ordinary
physical writes outside the invocation's observations and ownership. -/
inductive BatchLocalPath (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → CPU → List (List (PeerWrite layout ordinary)) →
    List instruction → List Event → RegisterMachine → CPU → Prop
  | nil (m) (s) : BatchLocalPath layout ordinary m s [] [] [] m s
  | cons {before next final s out op batch batches ast asts events}
      (view : VirtualState layout (applyBatch before batch) s)
      (projection : userProjection (op.width, ast) = some op)
      (retired : stepScalar.run (applyBatch before batch) = .ok (some ast) next)
      (frame : RAMFrame layout.owned (applyBatch before batch) next)
      (remaining : BatchLocalPath layout ordinary next (op.step s) batches asts events final out) :
      BatchLocalPath layout ordinary before s (batch :: batches) (ast :: asts)
        (observation op s :: events) final out

def fullEvent (base stack : Addr) (event : Event) : Event :=
  let relative := (event.pc - Routine.decode.address base).toNat
  let bytes := Routine.decode.instructions.flatMap Array.toList
  let halfword := bytes[relative + 1]!.toBitVec ++ bytes[relative]!.toBitVec
  let length := if is_aligned_vaddr (.Virtaddr event.pc) 4 || !isRVC halfword then 4 else 2
  { event with fetched := addressSpan event.pc length, sp := stack }

def Callable {i : Invocation} {p : Placement} {a : Authority} {s : CPU} {m : RegisterMachine}
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    : Prop :=
  Input i p a s → VirtualState layout m s → PeerPlatform layout ordinary m s →
  (∀ q, p.footprint i.call q → layout.observed q) →
    ∃ events : List Event,
      events =
        (decodePublicEvents p.code.base i.encoded i.items i.offset i.bytes).map
          (fullEvent p.code.base p.stack.base) ∧
      events.length ≤ 2048 * (1 + i.bytes.size) ∧
      SafeTrace i.call p a [] events ∧
      (∀ event ∈ events, event.sp = p.stack.base) ∧
      ∀ peers : List (List (PeerWrite layout ordinary)), peers.length = events.length →
      ∃ final asts serial,
        BatchLocalPath layout ordinary m s peers asts events final serial ∧ asts.length = events.length ∧
        VirtualState layout final serial ∧
        SystemRegistersAgree m final ∧ NativeEffects m final ∧ RAMFrame ordinary m final ∧
        ((∀ peer ∈ peers, peer = []) → RAMFrame layout.owned m final) ∧
        final.regs.get? .PC = some p.returnAddress ∧
        (∀ r ∈ 1#5 :: calleeSaved, readGpr final r = readGpr m r) ∧
        i.resultAt (fun q => (final.mem[(layout.backing q).toNat]?).getD 0)
          ((readGpr final 10#5).getD 0).toNat ∧
        serial.mem = Rlp.ARM64.applyDecodeWrites i.items.base s.mem (decodeBodyWrites i.bytes i.items) ∧
        (∀ addr, ¬i.items.Contains addr → serial.mem.read8 addr = s.mem.read8 addr) ∧
        (∀ addr, (Region.mk i.items.base 8).Contains addr → serial.mem.read8 addr = s.mem.read8 addr) ∧
        (∀ q, p.footprint i.call q →
          (final.mem[(layout.backing q).toNat]?).getD 0 = serial.mem.read8 q)

end Discv5.RLPDecode.RISCV64User
