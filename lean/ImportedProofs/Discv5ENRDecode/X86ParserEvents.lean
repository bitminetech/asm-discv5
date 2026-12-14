import ImportedProofs.Discv5ENRDecode.X86Prefix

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


variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u v x y : Cpu} {extent off : Nat}
  {wire : ByteArray} {events other : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace second : List Rlp.Baseline.Event}

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def clearSetupEvents (base : Val) (layout : LinkLayout) (s : Cpu) :=
  (checkEvents base s ++ blockEvents base .at42 {}) ++
    [(base + BitVec.ofNat 64 Edge.clear.offset, Edge.clear.branch layout, [⟨true, callSlot s, 8⟩])]

theorem EntryRights.clear_events (h : EntryRights base layout a s)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat) :
    clearPrefixTrace layout s = clearSetupEvents base layout s := by
  have pc : (checkedState s).rip = base + 42#64 := by rw [h.branch, if_neg (by omega)]
  have start : parentTrace Block.at42.ops (checkedState s) = blockEvents base .at42 {} :=
    trace42 h.frame.live rfl pc
  have next : (clearSetup (checkedState s)).rip = base + BitVec.ofNat 64 Edge.clear.offset := by
    change (checkedState s).rip + 8#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  simp only [clearPrefixTrace, clearSetupEvents, h.events, start, next, h.clear_stack]

theorem Cleared.same_events (left : Cleared base layout a s t events) (right : Cleared base layout a v x other)
    (l : EntryRights base layout a s) (r : EntryRights base layout a v) (regs : s.regs = v.regs) :
    events = other := by
  have stack : callSlot s = callSlot v := by rw [callSlot, callSlot, regs]
  have out : s.regs.get .rdx = v.regs.get .rdx := by rw [regs]
  refine _root_.X86_64.discv5_zero.equal.publicTrace _ _ _ _ _ _ _ _ left.entry right.entry ?_
    left.complete right.complete
  exact ⟨rfl, (entry_effect s l.live).output.trans (out.trans (entry_effect v r.live).output.symm),
    rfl, l.clear_stack.trans (stack.trans r.clear_stack.symm),
    (clear_link base layout s).trans (clear_link base layout v).symm⟩

def parseSetupEvents (base : Val) (layout : LinkLayout) (s : Cpu) (size : Nat) :=
  (lengthEvents base s size ++ blockEvents base .at80 {rbx := s.regs.rdi, rbp := s.regs.rsi}) ++
    [(base + BitVec.ofNat 64 Edge.parse.offset, Edge.parse.branch layout, [⟨true, callSlot s, 8⟩])]

theorem CountRights.parse_events (h : CountRights base layout a s wire)
    (run : Cleared base layout a s t events) (inside : 0 < wire.size ∧ wire.size ≤ 300) :
    parseTrace layout t = parseSetupEvents base layout s wire.size := by
  obtain ⟨_, frame, pc⟩ := h.checked run
  rw [if_neg (by omega)] at pc
  have regs := run.length_registers
  have start : parentTrace Block.at80.ops (lengthState t) =
      blockEvents base .at80 {rbx := s.regs.rdi, rbp := s.regs.rsi} :=
    trace80 frame.live rfl pc regs.input regs.scratch
  have next : (parseSetup (lengthState t)).rip = base + BitVec.ofNat 64 Edge.parse.offset := by
    change (lengthState t).rip + 24#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  simp only [parseTrace, parseSetupEvents, h.length_events run, start, next, regs.slot]

theorem Parsed.same_events (left : Parsed base layout a s t u extent off wire len trace)
    (right : Parsed base layout a v x y extent off wire len second) (regs : s.regs = v.regs) :
    trace = second := by
  have place : parsePlace base layout s = parsePlace base layout v := by
    simp only [parsePlace, callSlot, regs]
  have same : (parseInvocation s extent off wire len).samePublic (parseInvocation v extent off wire len) := by
    simp only [Discv5.RLPDecode.Invocation.samePublic, parseInvocation, tableRegion, itemsPtr, regs, and_self]
  have entry := left.entry
  have scheduled := left.scheduled
  rw [place] at entry scheduled
  exact (Discv5.RLPDecode.X86.equal.publicTrace
    (parseInvocation s extent off wire len) (parseInvocation v extent off wire len)
    _ _ _ _ idle idle _ _ _ _ entry right.entry same
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) scheduled right.scheduled).1

end Discv5.ENRDecode.X86_64
