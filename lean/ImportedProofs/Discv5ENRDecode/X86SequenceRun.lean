import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86LoadFrame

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

open Rlp.Reference (Record recordAt)
open Portable (acceptedPrefix badRecordPrefixReference)

def sequenceNumber (wire : ByteArray) (rows : Array Record) :=
  Discv5.LoadBE.reference (rowBytes wire (recordAt rows 2))

structure SequenceReady (s v : Cpu) (a : Authority) (off : Nat) (wire : ByteArray)
    (rows : Array Record) : Prop extends AtRoot s v rows where
  payload : v.regs.get .r13 = dataBase s off
  bytes : Payload a v.mem (dataBase s off) wire
  signature : v.mem.readSize .q (localBase s + 40#64) = rowPtr s 1
  value : v.regs.rax.toNat = sequenceNumber wire rows

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

variable {rows : Array Record}

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

theorem Parsed.prefix_result (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (m : LoadMapping base layout a s)
    (valid : (dataBase s off).toNat + wire.size ≤ 2^64)
    (ok : Discv5.RLPDecode.reference .enr wire = .ok rows)
    {size : Nat} (enough : 10240 ≤ size) :
    (reference size wire = .invalidRecord ∧ ¬acceptedPrefix wire rows ∧
      ∃ seen v out, Limited 192 (family base layout) a u seen out ∧
        seen = prefixEvents base s off rows ++ rejectEvents base s ∧
        Returned s (badRecord v) out ∧ out.regs.get .rax = 4 ∧ out.mem = v.mem) ∨
    (acceptedPrefix wire rows ∧ ∃ seen v z access,
      Limited 160 (family base layout) a u seen v ∧ seen = prefixEvents base s off rows ∧
      v.rip = base + 251#64 ∧ Loaded base layout a .sequence v z (recordAt rows 2).length access ∧
      z.rip = base + 256#64 ∧ SequenceReady s z a off wire rows ∧
      loaded (chunks layout) base z ∧ loaded loadImage (loadBase base) z ∧
      ParseRegisters s v ∧ PrefixReady s u v off rows) := by
  obtain ⟨seen, v, ⟨steps, stepBound⟩, prefixEq, r, branch⟩ := p.prefix_check run h sep g w ok
  have code : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a :=
    ⟨h.code.code, h.code.separate⟩
  have image := steps.keeps_code code (p.image run h sep)
  rcases branch with ⟨yes, pc, ready⟩ | ⟨bad, pc⟩
  · have callee := steps.keeps_code (m.authority h.toClearRights) (p.load_image run h m)
    have bytes : Payload a v.mem (dataBase s off) wire := by
      rw [ready.memory]
      exact w.prefix_payload (p.wire_payload run h w) rows
    have wf := (p.success ok).2.2
    have fields := (wf.record 2 yes.2.2.1.1).2.2
    rw [yes.2.2.1.2] at fields
    obtain ⟨z, access, call, number⟩ := IsLoad.sequence.invoke h m r.regs pc image callee g
      yes.2.2.2.1 ready.start ready.count bytes w valid fields.2
    have keep := (call.frame r.regs h).locals.word (j := 40) (by decide)
    have payload := congrArg (fun regs : Regs => regs.r13) call.returns.registers
    refine .inr ⟨yes, seen, v, z, access, ⟨steps, stepBound⟩, prefixEq, pc, call, call.pc, ⟨call.root r h, payload.trans ready.payload,
      ?_, keep.trans ready.signature, number⟩, call.keeps_code code image,
      call.keeps_code (m.authority h.toClearRights) callee, r.regs, ready⟩
    rw [call.memory]
    exact bytes.push h w r.regs _
  · obtain ⟨_, out, ⟨tail, tailBound⟩, tailEq, returned, status, mem⟩ := h.toEntryRights.reject pc r.frame image
    exact .inl ⟨badRecordPrefixReference enough ok bad, bad, _, v, out, ⟨steps.append tail, by count_steps⟩,
      by rw [prefixEq, tailEq], returned, status, mem⟩

end Discv5.ENRDecode.X86_64
