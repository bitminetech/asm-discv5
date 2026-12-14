import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86HalfKey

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
open Portable (wireRowBytes)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key value : Record}

def validIdentity (wire : ByteArray) (value : Record) : Prop :=
  value.length = 2 ∧ wireRowBytes wire value = twoBytes 0x76 0x34

def identityEvents (base sp ptr : Val) (wire : ByteArray) (value : Record) :=
  let first := blockEvents base .at575 {}
  let both := first ++ versionEvents base ptr
  if value.length = 2 then
    if matchesName .w (halfValue (wireHalf wire value.offset)) 2 then
      both ++ blockEvents base .at600 {rsp := sp}
    else both
  else first

theorem ScanState.identity_branch (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (names : NameMapping base layout a s) (pc : t.rip = base + 575#64)
    (image : loaded (chunks layout) base t) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (size : wire.size ≤ 300) :
    ∃ seen u, Limited 40 (family base layout) a t seen u ∧
      seen = identityEvents base (localBase s) (keyAddress s off value) wire value ∧
      ScanState s u a off wire rows ∧
      u.regs.get .r15 = t.regs.get .r15 ∧
      ((validIdentity wire value ∧ u.rip = base + 886#64 ∧
        u.mem = localWrite s t.mem 24 (localRead s t.mem 24 ||| 1)) ∨
       (¬validIdentity wire value ∧ u.rip = base + 1158#64 ∧ u.mem = t.mem)) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  obtain ⟨first, state, ready, here⟩ := r.identity_size pc image h.code args (by omega)
  have firstEq : parentTrace Block.at575.ops t = blockEvents base .at575 {} := trace575 r.regs.live rfl pc
  split at here
  next two =>
    obtain ⟨_, ⟨next, versionBound⟩, nextEq, state', jump⟩ := state.version_test h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) ready (by omega)
    have both := first.append next
    split at jump
    next valid =>
      obtain ⟨last, final, done, mem⟩ := state'.identity_flag h g w o jump (both.keeps_code keep image)
      have lastEq : parentTrace Block.at600.ops (versionTest (idSize t)) =
          blockEvents base .at600 {rsp := localBase s} := trace600 state'.regs.live rfl jump state'.regs.stack
      exact ⟨_, _, ⟨both.append last, by count_steps⟩,
        by simp only [identityEvents, if_pos two, if_pos valid, firstEq, nextEq, lastEq], final, rfl, .inl ⟨⟨two, (is_v4 wire value two fit).mp valid⟩, done, mem⟩⟩
    next bad =>
      exact ⟨_, _, ⟨both, by count_steps⟩,
        by simp only [identityEvents, if_pos two, if_neg bad, firstEq, nextEq], state', rfl, .inr ⟨fun yes => bad ((is_v4 wire value two fit).mpr yes.2), jump, rfl⟩⟩
  next wrong => exact ⟨_, _, ⟨first, by count_steps⟩,
    by simp only [identityEvents, if_neg wrong, firstEq], state, rfl, .inr ⟨fun yes => wrong yes.1, here, rfl⟩⟩

def ipTest (t : Cpu) := nameTest t .w .rax 4 5 264 6

theorem ScanState.ip_test (r : ScanState s t a off wire rows) (names : NameMapping base layout a s)
    (pc : t.rip = base + 611#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value) (bytes : t.regs.get .rax = halfValue (wireHalf wire key.offset))
    (width : key.length = 2) (fit : key.offset + key.length ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at611.ops t) (ipTest t) ∧
    ScanState s (ipTest t) a off wire rows ∧ Dispatch base s (ipTest t) off key value ∧
    (ipTest t).rip = if wireRowBytes wire key = twoBytes 0x69 0x70 then base + 622#64 else base + 886#64 := by
  have run : Run a t Block.at611.ops (ipTest t) :=
    run_name_test a _ .w .rax 4 5 264 6 r.regs.live
      (by rw [args.names]; exact names.read 4 2 (by decide))
      (by simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at611) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := name_decision table args.names .w .rax 4 5 264 6 (by decide)
  simp only [bytes, pc, BitVec.add_assoc, is_ip wire key width fit] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
