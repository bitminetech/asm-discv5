import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86KeyOrder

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
open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)

def priorKey (s : Cpu) (m : Mem) (off : Nat) (wire : ByteArray) : Option Record → Prop
  | none => localRead s m 8 = 0
  | some prev => PreviousKey s m off wire prev

def orderedKey (wire : ByteArray) (key : Record) : Option Record → Prop
  | none => True
  | some prev => keyLt (wireRowBytes wire prev) (wireRowBytes wire key)

def allowedKey (wire : ByteArray) (key : Record) (prev : Option Record) : Prop :=
  key.kind = .bytes ∧ orderedKey wire key prev

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def gateEvents (base : Val) (s : Cpu) (off : Nat) (wire : ByteArray) (key : Record)
    (i : Nat) (previous : Option Record) :=
  let first := keyTestEvents base (localBase s) (rootAddress s) i
  let both := first ++ blockEvents base .at325 {rcx := rowPtr s i, rsp := localBase s}
  if key.kind = .bytes then
    match previous with
    | none => both
    | some prev => both ++ (blockEvents base .at346 {rsp := localBase s} ++
        orderEvents base (keyAddress s off prev) (keyAddress s off key) (rowBytes wire prev) (rowBytes wire key) 0)
  else first

theorem ScanState.key_gate (r : ScanState s t a off wire rows) (pc : t.rip = base + 295#64)
    (g : TableRights s a) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a)
    (i : Nat) (index : (t.regs.get .r15).toNat = i) (inside : i < rows.size)
    (wf : WellFormed rows wire) (len : wire.size ≤ 300)
    (previous : Option Record) (before : priorKey s t.mem off wire previous) :
    let key := recordAt rows i
    ∃ seen u, Limited 4250 (family base layout) a t seen u ∧
      seen = gateEvents base s off wire key i previous ∧ ScanState s u a off wire rows ∧
      u.mem = t.mem ∧ u.regs.get .r15 = t.regs.get .r15 ∧
      ((allowedKey wire key previous ∧ u.rip = base + 402#64 ∧ KeyArguments s u off key ∧
        key.offset + key.length ≤ wire.size) ∨ (¬allowedKey wire key previous ∧ u.rip = base + 1158#64)) := by
  dsimp only
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  obtain ⟨_, ⟨first, firstBound⟩, firstEq, checked, cursor, kind⟩ := r.key pc g image code i index inside
  by_cases byte : (recordAt rows i).kind = .bytes
  case neg =>
    exact ⟨_, _, ⟨first, by count_steps⟩, by simpa only [gateEvents, if_neg byte] using firstEq,
      checked, rfl, rfl, .inr ⟨fun yes => byte yes.1, kind.trans (if_neg byte)⟩⟩
  rw [if_pos byte] at kind
  have fields := (wf.record i inside).2.2
  rw [byte] at fields
  obtain ⟨second, state, ptr, width, prior, next⟩ :=
    checked.read_key kind g i inside cursor (first.keeps_code keep image) code
  have head := first.append second
  have secondEq : parentTrace Block.at325.ops (keyChecked t) =
      blockEvents base .at325 {rcx := rowPtr s i, rsp := localBase s} :=
    trace325 checked.regs.live rfl kind cursor checked.regs.stack
  let v := keyRead (keyChecked t)
  have args : KeyArguments s v off (recordAt rows i) := ⟨ptr, width⟩
  change v.rip = if localRead s t.mem 8 = 0 then base + 402#64 else base + 346#64 at next
  cases previous with
  | none =>
    exact ⟨_, v, ⟨head, by count_steps⟩,
      by simp only [gateEvents, if_pos byte, firstEq, secondEq], state, rfl, rfl, .inl ⟨⟨byte, trivial⟩, next.trans (if_pos before), args, fields.2⟩⟩
  | some prev =>
    change PreviousKey s t.mem off wire prev at before
    have ne : localRead s t.mem 8 ≠ 0 := before.ptr.symm ▸ before.nonzero
    rw [if_neg ne] at next
    obtain ⟨_, u, ⟨last, lastBound⟩, lastEq, final, mem, reg, key, decision⟩ :=
      state.order g next (head.keeps_code keep image) code before prior args fields.2 len
    refine ⟨_, u, ⟨head.append last, by count_steps⟩,
      by simp only [gateEvents, if_pos byte, firstEq, secondEq, lastEq], final, mem, reg, ?_⟩
    split at decision
    next lt => exact .inl ⟨⟨byte, lt⟩, decision, key, fields.2⟩
    next ge => exact .inr ⟨fun yes => ge yes.2, decision⟩

end Discv5.ENRDecode.X86_64
