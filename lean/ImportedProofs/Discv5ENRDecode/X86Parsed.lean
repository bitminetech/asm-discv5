import ImportedProofs.Discv5ENRDecode.X86ParseEntry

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

open Discv5.RLPDecode.X86 (target)
open Discv5.RLPDecode (Invocation)
open Rlp.Baseline (Entry SafeTrace Event)

def idle (_ : Nat) (memory : Crypto.Baseline.Memory) := memory

structure Parsed (base : Val) (layout : LinkLayout) (a : Authority) (s t u : Cpu)
    (extent off : Nat) (wire : ByteArray) (len : 0 < wire.size ∧ wire.size ≤ 300)
    (trace : List Event) : Prop where
  replay : LinkedReplay (family base layout) a t (parseTrace layout t) (parseCall base layout t)
  entry : Entry target .decode (parseRequest s extent off wire) (parsePlace base layout s) a
    (parseCall base layout t)
  scheduled : target.run (parsePlace base layout s) a idle (2048 * (1 + wire.size))
    (parseCall base layout t) = some (u, trace)
  returned : target.returned (parsePlace base layout s) (parseCall base layout t) u
  result : (parseInvocation s extent off wire len).resultAt u.mem.read (u.regs.get .rax).toNat
  length : trace.length ≤ 2048 * (1 + wire.size)
  safe : SafeTrace (parseRequest s extent off wire) (parsePlace base layout s) a [] trace
  effects : target.callsAndEffects .decode (parseCall base layout t) trace
  timing : target.timing (parseCall base layout t) trace
  disclosure : target.disclosures (parseRequest s extent off wire) (parseCall base layout t) u trace

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Event}

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem ParseMapping.parse (h : ParseMapping base layout a s extent off wire)
    (run : Cleared base layout a s t events) (admit : 0 < wire.size ∧ wire.size ≤ 300) :
    ∃ u trace, Parsed base layout a s t u extent off wire admit trace := by
  obtain ⟨steps, start, out, seen, scheduled, returned, result, time, safe, effects, timing, disclose, _⟩ :=
    h.execute run admit (peer := idle) (fun _ _ _ _ => rfl)
  exact ⟨out, seen, steps, start, scheduled, returned, result, time, safe, effects, timing, disclose⟩

private theorem reference_frame (i : Invocation) (place : Rlp.Baseline.Placement)
    (auth : Authority) (c out : Cpu) (seen : List Event)
    (start : Entry target .decode i.call place auth c)
    (execution : target.run place auth idle (2048 * (1 + i.bytes.size)) c = some (out, seen))
    (addr : Val) (stack : ¬place.stack.Contains addr) (items : ¬i.items.Contains addr) :
    out.mem.read addr = c.mem.read addr :=
  Discv5.RLPDecode.X86.equal.frame i place auth c out seen start execution addr stack items

theorem Parsed.frame_byte (p : Parsed base layout a s t u extent off wire len trace)
    (addr : Val) (stack : ¬(parsePlace base layout s).stack.Contains addr)
    (items : ¬(tableRegion s).Contains addr) :
    u.mem.read addr = (parseCall base layout t).mem.read addr :=
  reference_frame (parseInvocation s extent off wire len)
    (parsePlace base layout s) a (parseCall base layout t) u trace p.entry p.scheduled addr stack items

theorem Parsed.pc (p : Parsed base layout a s t u extent off wire len trace) :
    u.rip = base + 109#64 := p.returned.1.1

theorem Parsed.after (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) : ParseRegisters s u := by
  obtain ⟨_, sp, saved, forward, live⟩ := p.returned.1
  have r := run.length_registers
  refine ⟨live, forward, ?_, ?_, ?_, ?_⟩
  · have stack : (parseCall base layout t).regs.get .rsp = callSlot s := r.slot
    rw [sp, stack, callSlot]
    bv_omega
  · exact (saved .rbx (by decide)).trans r.input
  · exact (saved .rbp (by decide)).trans r.scratch
  · exact (saved .r12 (by decide)).trans r.output

theorem Parsed.payload (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) :
    u.regs.get .r13 = s.regs.get .rdi + encodedOffset (lengthState t) := by
  have keep := p.returned.1.2.2.1 .r13 (by decide)
  rw [keep]
  change encodedOffset (lengthState t) + (lengthState t).regs.get .rbx = _
  rw [run.length_registers.input, BitVec.add_comm]

end Discv5.ENRDecode.X86_64
