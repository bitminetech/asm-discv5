import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86TripleMatch

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TracePorts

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

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def threeReadEvents (base ptr : Val) : List Crypto.X86_64.Event :=
  ([(base + 657#64, Extra.first.instr, [⟨false, ptr, 2⟩])] ++
    blockEvents base .at660 {rsi := ptr}) ++ [(base + 664#64, Extra.pack.instr, [])]

theorem ScanState.three_read (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 657#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (fit : key.offset + 3 ≤ wire.size) :
    ∃ trace, Limited 16 (family base layout) a t trace (thirdReady t) ∧
      trace = threeReadEvents base (keyAddress s off key) ∧
      ScanState s (thirdReady t) a off wire rows ∧ Dispatch base s (thirdReady t) off key value ∧
      (thirdReady t).rip = base + 667#64 ∧
      (mergeThird (thirdReady t)).regs.get .rax = thirdWord wire key.offset := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  have first := Special.udpPrefix.replay pc r.regs.live image code (by
    intro access hit
    change access ∈ [⟨false, t.regs.get .rsi, 2⟩] at hit
    rw [List.mem_singleton] at hit
    subst access; rw [args.keyArgs.ptr]; exact r.bytes.grant _ _ (by omega))
  rw [show step Special.udpPrefix.operation.instr t = firstHalf t from
    half_step t .rax .rsi 3 r.regs.live] at first
  have here : (firstHalf t).rip = base + 660#64 := by
    change t.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have ready : ScanState s (firstHalf t) a off wire rows := ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩
  obtain ⟨run, high⟩ := ready.octet .rcx 2 (key := key) args.keyArgs.ptr (by omega)
  have second := Run.replay (b := .at660) run here (first.keeps_code keep image) code
  have mid : (thirdLoad t).rip = base + 664#64 := by
    change (firstHalf t).rip + 4#64 = _
    rw [here, BitVec.add_assoc]; rfl
  have both := first.append second
  have last := Special.widen.replay mid run.live (both.keeps_code keep image) code (by simp [Special.operation, Extra.data])
  rw [show step Special.widen.operation.instr (thirdLoad t) = thirdReady t from
    step_third _ run.live] at last
  have after : (thirdReady t).rip = base + 667#64 := by
    change (thirdLoad t).rip + 3#64 = _
    rw [mid, BitVec.add_assoc]; rfl
  have low := half_read r.bytes .rax .rsi 3 _ args.keyArgs.ptr (by omega)
  have secondEq : parentTrace Block.at660.ops (firstHalf t) =
      blockEvents base .at660 {rsi := keyAddress s off key} :=
    trace660 r.regs.live rfl here args.keyArgs.ptr
  exact ⟨_, ⟨both.append last, by count_steps⟩,
    by rw [pc, secondEq, mid]; simp only [threeReadEvents, Special.operation, Extra.data, args.keyArgs.ptr], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, after,
    third_data t _ low high⟩

end Discv5.ENRDecode.X86_64
