import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Payload

import ImportedProofs.Discv5ENRDecode.X86TraceRoot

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

open Rlp.Reference (Record recordAt WellFormed)
open Portable (acceptedPrefix signatureShape sequenceShape)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

variable {rows : Array Record}

structure PrefixReady (s u v : Cpu) (off : Nat) (rows : Array Record) : Prop where
  payload : v.regs.get .r13 = dataBase s off
  memory : v.mem = prefixMemory s u.mem rows
  signature : v.mem.readSize .q (localBase s + 40#64) = rowPtr s 1
  start : v.regs.get .rdi = dataBase s off + BitVec.ofNat 64 (recordAt rows 2).offset
  count : v.regs.get .rsi = BitVec.ofNat 64 (recordAt rows 2).length

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private instance (rows : Array Record) : Decidable (signatureShape rows) := by
  unfold signatureShape
  infer_instance

def prefixEvents (base : Val) (s : Cpu) (off : Nat) (rows : Array Record) :=
  let first := blockEvents base .at109 {} ++ rootEvents base s
  let second := first ++ signatureCheckEvents base s rows
  let third := second ++ sequenceHeaderEvents base s rows.size
  if (recordAt rows 0).kind = .list then
    if signatureShape rows then
      if 2 < rows.size ∧ (recordAt rows 2).kind = .bytes then
        third ++ sequenceValueEvents base (dataBase s off) s (recordAt rows 2)
      else third
    else second
  else first

theorem Parsed.prefix_check (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) (g : TableRights s a)
    (w : WireRights s a base layout off wire)
    (ok : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    ∃ seen v, Limited 160 (family base layout) a u seen v ∧ seen = prefixEvents base s off rows ∧
      AtRoot s v rows ∧
      ((acceptedPrefix wire rows ∧ v.rip = base + 251#64 ∧ PrefixReady s u v off rows) ∨
       (¬acceptedPrefix wire rows ∧ v.rip = base + 1158#64)) := by
  obtain ⟨status, frame⟩ := p.status_replay run h sep
  obtain ⟨pc, _, wf⟩ := p.success ok
  have prior := p.after run
  have regs : ParseRegisters s (afterParse u) :=
    ⟨prior.live, prior.forward, prior.stack, prior.input, prior.scratch, prior.output⟩
  have table : Table s (afterParse u).mem rows := p.table ok
  have target : canonical (base + 1158#64) = true := (h.code.code 1158 (by rw [size_eq]; decide)).1
  have top := run_root regs table g pc target
  have code : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a :=
    ⟨h.code.code, h.code.separate⟩
  have image := p.image run h sep
  have first := status.append (Run.replay (b := .at118) top pc (status.keeps_code code image) h.code)
  obtain ⟨root, splitPC⟩ := check_root regs frame table g pc wf.nonempty
  have statusEq : parentTrace Block.at109.ops u = blockEvents base .at109 {} := trace109 prior.live rfl p.pc
  have rootEq := root_events regs table g pc
  by_cases list : (recordAt rows 0).kind = .list
  case neg => exact ⟨_, _, ⟨first, by count_steps⟩,
    by simp only [prefixEvents, if_neg list, statusEq, rootEq], root, .inr ⟨fun accepted => list accepted.1, splitPC.trans (if_neg list)⟩⟩
  rw [if_pos list] at splitPC
  obtain ⟨_, v, ⟨sigRun, sigBound⟩, sigEq, state, ptr, mem, sig⟩ := signature_checked wf len.2 splitPC root g
    (first.keeps_code code image) h.code
  have second := first.append sigRun
  rcases sig with ⟨sig, next, cursor⟩ | ⟨reject, next⟩
  · obtain ⟨_, b, ⟨headerRun, headerBound⟩, headerEq, state', ptr', mem', saved, header⟩ := sequence_header next state cursor g
      (second.keeps_code code image) h.code
    have third := second.append headerRun
    rcases header with ⟨fields, here, seq⟩ | ⟨reject, here⟩
    · have address : b.regs.get .r13 = dataBase s off := ptr'.trans (ptr.trans (p.offset run h))
      have memory : b.mem = prefixMemory s u.mem rows := by
        rw [mem', mem]
        exact congrArg (fun m => localWrite s m 40 (rowPtr s 1)) (root_stored s (afterParse u) rows)
      have payload : Payload a b.mem (b.regs.get .r13) wire := by
        rw [memory, address]
        exact w.prefix_payload (p.wire_payload run h w) rows
      obtain ⟨_, z, ⟨last, lastBound⟩, lastEq, state'', ptr'', mem'', outcome⟩ := sequence_value here state' seq g
        (third.keeps_code code image) h.code wf len.2 fields payload
      refine ⟨_, _, ⟨third.append last, by count_steps⟩,
        by simp only [prefixEvents, if_pos list, if_pos sig, if_pos fields, statusEq, rootEq, sigEq, headerEq, lastEq, address], state'', ?_⟩
      rcases outcome with ⟨shape, hit, start, count⟩ | ⟨reject, miss⟩
      · rw [address] at start
        exact .inl ⟨⟨list, sig, shape⟩, hit, ptr''.trans address, mem''.trans memory,
          by rw [mem'']; exact saved, start, count⟩
      · exact .inr ⟨fun accepted => reject accepted.2.2, miss⟩
    · exact ⟨_, _, ⟨third, by count_steps⟩,
        by simp only [prefixEvents, if_pos list, if_pos sig, if_neg reject, statusEq, rootEq, sigEq, headerEq], state', .inr ⟨fun accepted => reject accepted.2.2.1, here⟩⟩
  · exact ⟨_, _, ⟨second, by count_steps⟩,
      by simp only [prefixEvents, if_pos list, if_neg reject, statusEq, rootEq, sigEq], state, .inr ⟨fun accepted => reject accepted.2.1, next⟩⟩

end Discv5.ENRDecode.X86_64
