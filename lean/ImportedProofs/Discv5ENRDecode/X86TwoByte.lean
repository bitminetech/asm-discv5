import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86DispatchTest

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TraceFields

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

def firstHalf (t : Cpu) := halfLoad t .rax .rsi 3
def identifierTest (t : Cpu) := nameTest (firstHalf t) .w .rax 0 4 36 2

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key value : Record}

def twoByteEvents (base ptr : Val) : List Crypto.X86_64.Event :=
  [(base + 566#64, Extra.first.instr, [⟨false, ptr, 2⟩])] ++
    blockEvents base .at569 {r11 := namePtr base}

theorem ScanState.two_byte (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 566#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + 2 ≤ wire.size) :
    ∃ seen, Limited 8 (family base layout) a t seen (identifierTest t) ∧
      seen = twoByteEvents base (keyAddress s off key) ∧
      ScanState s (identifierTest t) a off wire rows ∧
      Dispatch base s (identifierTest t) off key value ∧
      (identifierTest t).regs.get .rax = halfValue (wireHalf wire key.offset) ∧
      (identifierTest t).rip = if matchesName .w (halfValue (wireHalf wire key.offset)) 0
        then base + 575#64 else base + 611#64 := by
  have read : DataPermitted a ⟨false, t.regs.get .rsi, 2⟩ := by
    rw [args.keyArgs.ptr]; exact r.bytes.grant _ _ fit
  have first := Special.prefix.replay pc r.regs.live image h.code (by
    intro access hit
    change access ∈ [⟨false, t.regs.get .rsi, 2⟩] at hit
    rw [List.mem_singleton] at hit
    subst access; exact read)
  rw [show step Special.prefix.operation.instr t = firstHalf t from
    half_step t .rax .rsi 3 r.regs.live] at first
  have here : (firstHalf t).rip = base + 569#64 := by
    change t.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have ptr : (firstHalf t).regs.get .r11 = namePtr base := args.names
  have run : Run a (firstHalf t) Block.at569.ops (identifierTest t) :=
    run_name_test a _ .w .rax 0 4 36 2 r.regs.live
      (by rw [ptr]; exact names.read 0 2 (by decide))
      (by simp only [here, BitVec.add_assoc]; exact (h.code.code 611 (by rw [size_eq]; decide)).1)
  have second := run.replay (b := .at569) here
    (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code
  have bytes : (firstHalf t).regs.get .rax = halfValue (wireHalf wire key.offset) :=
    half_read r.bytes .rax .rsi 3 _ args.keyArgs.ptr fit
  have secondEq : parentTrace Block.at569.ops (firstHalf t) = blockEvents base .at569 {r11 := namePtr base} :=
    trace569 r.regs.live rfl here ptr
  refine ⟨_, ⟨first.append second, by count_steps⟩,
    by rw [pc, secondEq]; simp only [twoByteEvents, Special.operation, Extra.data, args.keyArgs.ptr], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, bytes, ?_⟩
  have cmp := name_decision (t := firstHalf t) table ptr .w .rax 0 4 36 2 (by decide)
  simp only [bytes, here, BitVec.add_assoc] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
