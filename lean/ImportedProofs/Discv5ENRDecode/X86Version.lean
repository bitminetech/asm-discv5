import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86IdentitySize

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

def versionHalf (t : Cpu) := halfLoad t .rcx .r8 4
def versionTest (t : Cpu) := nameTest (versionHalf t) .w .rcx 2 5 558 6

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key value : Record}

def versionEvents (base ptr : Val) : List Crypto.X86_64.Event :=
  [(base + 585#64, Extra.second.instr, [⟨false, ptr, 2⟩])] ++
    blockEvents base .at589 {r11 := namePtr base}

theorem ScanState.version_test (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 585#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : value.offset + 2 ≤ wire.size) :
    ∃ seen, Limited 16 (family base layout) a t seen (versionTest t) ∧
      seen = versionEvents base (keyAddress s off value) ∧
      ScanState s (versionTest t) a off wire rows ∧
      (versionTest t).rip = if matchesName .w (halfValue (wireHalf wire value.offset)) 2
        then base + 600#64 else base + 1158#64 := by
  have read : DataPermitted a ⟨false, t.regs.get .r8, 2⟩ := by
    rw [args.payload]; exact r.bytes.grant _ _ fit
  have first := Special.suffix.replay pc r.regs.live image h.code (by
    intro access hit
    change access ∈ [⟨false, t.regs.get .r8, 2⟩] at hit
    rw [List.mem_singleton] at hit
    subst access; exact read)
  rw [show step Special.suffix.operation.instr t = versionHalf t from
    half_step t .rcx .r8 4 r.regs.live] at first
  have here : (versionHalf t).rip = base + 589#64 := by
    change t.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have ptr : (versionHalf t).regs.get .r11 = namePtr base := args.names
  have run : Run a (versionHalf t) Block.at589.ops (versionTest t) :=
    run_name_test a _ .w .rcx 2 5 558 6 r.regs.live
      (by rw [ptr]; exact names.read 2 2 (by decide))
      (by simp only [here, BitVec.add_assoc]; exact (h.code.code 1158 (by rw [size_eq]; decide)).1)
  have second := run.replay (b := .at589) here
    (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code
  have bytes : (versionHalf t).regs.get .rcx = halfValue (wireHalf wire value.offset) :=
    half_read r.bytes .rcx .r8 4 _ args.payload fit
  have secondEq : parentTrace Block.at589.ops (versionHalf t) = blockEvents base .at589 {r11 := namePtr base} :=
    trace589 r.regs.live rfl here ptr
  refine ⟨_, ⟨first.append second, by count_steps⟩,
    by rw [pc, secondEq]; simp only [versionEvents, Special.operation, Extra.data, args.payload], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_⟩
  have cmp := name_decision (t := versionHalf t) table ptr .w .rcx 2 5 558 6 (by decide)
  simp only [bytes, here, BitVec.add_assoc] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
