import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86ValueAddress
import ImportedProofs.Discv5ENRDecode.RowGeometry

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

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {extent : Nat}

theorem ParseMapping.span (h : ParseMapping base layout a s extent off wire) :
    (s.regs.get .rdi).toNat + (off + wire.size) ≤ 2^64 ∧ 24 ≤ off := by
  have valid := h.input.1.1.1
  have fit := h.input.1.2.2.2.1
  change (s.regs.get .rdi).toNat + extent ≤ 2^64 at valid
  change off + 1 * wire.size ≤ extent at fit
  exact ⟨by omega, h.input.1.2.1⟩

theorem ParseMapping.data_valid (h : ParseMapping base layout a s extent off wire) :
    (dataBase s off).toNat + wire.size ≤ 2^64 := by
  have room := h.span.1
  rw [dataBase, BitVec.toNat_add, BitVec.toNat_ofNat]
  have addr := Nat.mod_le ((s.regs.get .rdi).toNat + off % 2^64) (2^64)
  have offBound := Nat.mod_le off (2^64)
  omega

theorem ParseMapping.not_end (h : ParseMapping base layout a s extent off wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (i : Nat) (later : i + 1 < rows.size) : keyAddress s off (recordAt rows i) ≠ 0 := by
  have inside := decodedNonlastOffset parsed i later
  obtain ⟨fit, lower⟩ := h.span
  intro zero
  have address := congrArg BitVec.toNat zero
  rw [keyAddress, dataBase, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + (recordAt rows i).offset < 2^64),
    Nat.mod_eq_of_lt (by omega : (s.regs.get .rdi).toNat + (off + (recordAt rows i).offset) < 2^64)] at address
  change _ = (0 : Nat) at address
  omega

def valueReady (t : Cpu) := scaleField (selectValue (valueGuard (pairLimit t)))

structure PairSetup (s t u : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) (i : Nat) : Prop where
  key : KeyArguments s u off (recordAt rows i)
  prior : PreviousKey s u.mem off wire (recordAt rows i)
  index : u.regs.get .r15 = t.regs.get .r15
  value : u.regs.get .rcx = rowPtr s (i + 1)
  count : localRead s u.mem 16 = localRead s t.mem 16
  flags : localRead s u.mem 24 = localRead s t.mem 24
  stride : u.regs.get .r10 = BitVec.ofNat 64 (24 * pairCount s t.mem)
  unchanged : Unchanged t.mem u.mem (outputBase s) 3208
  present : i + 1 < rows.size
  room : pairCount s t.mem < 128

theorem ScanState.prepare (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 402#64) (image : loaded (chunks layout) base t)
    (g : TableRights s a) (h : ParseMapping base layout a s extent off wire)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (i : Nat) (index : (t.regs.get .r15).toNat = i) (inside : i < rows.size)
    (args : KeyArguments s t off (recordAt rows i))
    (bound : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size) :
    ∃ seen u, Limited 48 (family base layout) a t seen u ∧ ScanState s u a off wire rows ∧
      ((u.rip = base + 455#64 ∧ PairSetup s t u off wire rows i) ∨
        (u.rip = base + 1158#64 ∧ (128 ≤ pairCount s t.mem ∨ rows.size ≤ i + 1))) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  obtain ⟨first, state, count, limit⟩ := r.limit args pc g h.toCountRights w o image
  split at limit
  next full => exact ⟨_, _, ⟨first, by count_steps⟩, state, .inr ⟨limit, .inl full⟩⟩
  next available =>
    obtain ⟨second, state', cursor, present⟩ := state.value_guard g limit (first.keeps_code keep image)
      h.code i index inside
    have both := first.append second
    split at present
    next absent => exact ⟨_, _, ⟨both, by count_steps⟩, state', .inr ⟨present, .inr absent⟩⟩
    next existsValue =>
      have room := Nat.lt_of_not_ge available
      have addr : (valueGuard (pairLimit t)).regs.get .r10 = localRead s t.mem 16 := count
      obtain ⟨_, ⟨third, addressBound⟩, result, here, ptr, scale⟩ := state'.address present
        (both.keeps_code keep image) h.code _ cursor (by rw [addr]; exact room)
      have later := Nat.lt_of_not_ge existsValue
      have prior := args.previous r.regs g (h.not_end parsed i later) bound
      obtain ⟨_, saved, out⟩ := r.remember args g h.toCountRights w o
      rw [addr] at scale
      exact ⟨_, valueReady t, ⟨both.append third, by count_steps⟩, result,
        .inl ⟨here, ⟨args.ptr, args.width⟩, prior, rfl, ptr, saved 16 (by decide), saved 24 (by decide),
          scale, out, later, room⟩⟩

end Discv5.ENRDecode.X86_64
