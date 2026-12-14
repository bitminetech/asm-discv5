import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Advance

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
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

def pairMemory (s : Cpu) (m : Mem) (n : Nat) (key value : Record) :=
  let p := pairPtr s n
  let result := headFields m p key value
  if value.kind = .bytes then
    valueFields result p (BitVec.ofNat 64 value.offset) (BitVec.ofNat 64 value.length)
  else listFields result p value

def fieldDest (wire : ByteArray) (key value : Record) : Val :=
  if value.kind = .bytes then selected (wireRowBytes wire key) else 886

structure Published (base : Val) (s t u : Cpu) (off : Nat) (wire : ByteArray)
    (n : Nat) (key value : Record) : Prop where
  frame : FieldFrame s off wire t.mem u.mem
  writes : u.mem = pairMemory s t.mem n key value
  retained : u.regs.get .r15 = t.regs.get .r15
  dest : u.rip = base + fieldDest wire key value
  arguments : value.kind = .bytes → Dispatch base s u off key value

def publishEvents (base : Val) (s : Cpu) (off : Nat) (wire : ByteArray)
    (i n : Nat) (key value : Record) :=
  let first := blockEvents base .at455
    {r12 := outputBase s, r10 := BitVec.ofNat 64 (24 * n), rcx := rowPtr s (i + 1)}
  if value.kind = .bytes then
    (first ++ blockEvents base .at542 {r10 := pairPtr s n}) ++ selectEvents base (keyAddress s off key) wire key
  else first ++ publishListEvents base (pairPtr s n) value

theorem ScanState.publish (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (g : TableRights s a)
    (names : NameMapping base layout a s) (pc : t.rip = base + 455#64)
    (image : loaded (chunks layout) base t) (table : loaded nameImage (namePtr base) t)
    (setup : PairSetup s v t off wire rows i)
    (fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ seen u, Limited 160 (family base layout) a t seen u ∧
      seen = publishEvents base s off wire i (pairCount s v.mem) (recordAt rows i) (recordAt rows (i+1)) ∧
      ScanState s u a off wire rows ∧
      Published base s t u off wire (pairCount s v.mem) (recordAt rows i) (recordAt rows (i+1)) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  obtain ⟨first, state, regs, args, frame, head, jump⟩ := r.pair_branch h o g pc image setup
  have firstEq : parentTrace Block.at455.ops t = blockEvents base .at455
      {r12 := outputBase s, r10 := BitVec.ofNat 64 (24 * pairCount s v.mem), rcx := rowPtr s (i + 1)} :=
    trace455 r.regs.live rfl pc r.regs.output setup.stride setup.value
  split at jump
  next bytes =>
    obtain ⟨mid, ready, dispatch, saved, written, here⟩ := state.byte_branch h o jump
      (first.keeps_code keep image) regs setup.room args (by omega)
    have both := first.append mid
    obtain ⟨_, u, ⟨last, lastBound⟩, selectEq, done, final, cursor, mem, atPC⟩ := ready.select_name h names here
      (both.keeps_code keep image) (both.keeps_code names.code table) dispatch fit small
    have midEq : parentTrace Block.at542.ops (pairBranch t) =
        blockEvents base .at542 {r10 := pairPtr s (pairCount s v.mem)} :=
      trace542 state.regs.live rfl jump regs.slot
    refine ⟨_, u, ⟨both.append last, by count_steps⟩,
      by simp only [publishEvents, if_pos bytes, firstEq, midEq, selectEq], done, ⟨?_, ?_, cursor, ?_, fun _ => final⟩⟩
    · rw [mem]; exact frame.trans saved
    · rw [mem, written, head, pairMemory, if_pos bytes]
    · rw [fieldDest, if_pos bytes]; exact atPC
  next list =>
    obtain ⟨_, u, ⟨last, lastBound⟩, listEq, done, here, cursor, saved, written⟩ := state.publish_list h o jump
      (first.keeps_code keep image) regs setup.room
    refine ⟨_, u, ⟨first.append last, by count_steps⟩,
      by simp only [publishEvents, if_neg list, firstEq, listEq], done, ⟨frame.trans saved, ?_, cursor, ?_, fun h => False.elim (list h)⟩⟩
    · rw [written, head, pairMemory, if_neg list]
    · rw [fieldDest, if_neg list]; exact here

end Discv5.ENRDecode.X86_64
