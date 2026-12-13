import ImportedProofs.Secp256k1Verify.X86_64.SGate
import ImportedProofs.Secp256k1Verify.X86_64.LoadHash
import ImportedProofs.Secp256k1Verify.X86_64.ReducePath
import ImportedProofs.Secp256k1Verify.X86_64.ScalarLocal

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.P256.ModMul.X86_64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.X86_64 (checked_access read_limbs_of_agreement)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length modulusWordsAt)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_of_events)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def hashValue (s : Cpu) := (digestWords (byteView s.mem) (s.regs.get .rsi)).value

theorem Entry.order_at {s u : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (source : u.regs.get .r15 = s.rip + 0x1830#64)
    (stable : ∀ p, (linked s).Contains p → u.mem.read p = s.mem.read p) :
    (modulusWordsAt u).value = order := by
  let slot := regionSlice (linked s) 0x1830 32
  have fits : 0x1830 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have same := read_limbs_of_agreement s.mem u.mem slot (regionSlice_valid _ _ _ h.image.extent fits)
    (by change 32 ≤ 32; decide) (fun p hit => stable p (regionSlice_inside _ _ _ h.image.extent fits p hit))
  have form : modulusWordsAt u = readLimbs u.mem slot.base := by
    unfold modulusWordsAt readLimbs
    rw [source]
    rfl
  rw [form, same]
  exact curve.orderValue

private theorem Entry.hash_store_grants {s u : Cpu} {a : Authority} (h : Entry s a)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) :
    DataGrants a (storeScalar 0x260#64) u := by
  apply data_grants_of_events (store_access u 0x260#64 live)
  intro access member p byte
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨off, picked, rfl⟩ := member
  have loc : u.regs.get .rsp + (0x260#64 + off) = (stack s).base + (1528#64 + off) := by
    rw [sp]
    change (s.regs.get .rsp - 888#64) + (0x260#64 + off) =
      (s.regs.get .rsp - 1808#64) + (1528#64 + off)
    bv_omega
  rw [loc] at byte
  rcases picked with rfl | rfl | rfl | rfl
  · exact checked_access true h.stackWrite.extent h.stackWrite.write 1528 8
      (by change _ ≤ 1808; decide) p (by simpa using byte)
  · exact checked_access true h.stackWrite.extent h.stackWrite.write 1536 8
      (by change _ ≤ 1808; decide) p (by simpa using byte)
  · exact checked_access true h.stackWrite.extent h.stackWrite.write 1544 8
      (by change _ ≤ 1808; decide) p (by simpa using byte)
  · exact checked_access true h.stackWrite.extent h.stackWrite.write 1552 8
      (by change _ ≤ 1808; decide) p (by simpa using byte)

structure HashPrepared (s u t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x186#64
  state : ScalarState s t
  signatureR : localWord s t 544 = rValue s
  signatureS : localWord s t 576 = sValue s
  digest : localWord s t 608 = hashValue s % order
  frame : ∀ p, ¬ (pointSlot s 576 64).Contains p → t.mem.read p = u.mem.read p

structure LocalTraceAt (s u : Cpu) (off : Nat) : Prop where
  pc : u.rip = s.rip + BitVec.ofNat 64 off
  sp : u.regs.get .rsp = s.regs.get .rsp - 888#64
  live : u.ms = none

structure HashTrace (s u : Cpu) (events : List Event) : Prop where
  start : LocalTraceAt s u 0xff
  pointer : u.regs.get .r13 = s.regs.get .rsi
  loadedPC : (loadedHash u).rip = s.rip + 0x13b#64
  loadedLive : (loadedHash u).ms = none
  loadedOrder : (loadedHash u).regs.get .r15 = s.rip + 0x1830#64
  savedAt : LocalTraceAt s (execute reduceOrder (loadedHash u)) 0x166
  exactTrace : events = (hashPrefixTrace u ++ reducedTrace (loadedHash u)) ++
    parentTrace (storeScalar 0x260#64) (execute reduceOrder (loadedHash u))

theorem Entry.hash_stage_observed {s l u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (family s.rip) a s history u) (lifted : LiftReturned s l)
    (gate : STest s l u) (sGood : ¬ (sValue s = 0 ∨ halfOrder < sValue s)) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ HashPrepared s u t ∧ events.length ≤ 28 ∧ HashTrace s u events := by
  let root := h.executable .verify
  have atLoad : u.rip = s.rip + 0xff#64 := by rw [gate.pc, if_neg sGood]
  obtain ⟨lead, loaded⟩ := h.read_hash_stage atLoad gate.live gate.stack gate.hash (past.keeps_code root (h.code .verify))
  let v := loadedHash u
  let w := execute reduceOrder v
  let t := execute (storeScalar 0x260#64) w
  have moved : v.mem = writeLimbs u.mem (pointSlot s 576 32).base (words u) := by
    rw [loaded.memory, point_slot_base, gate.stack]
  have fitR : 1464 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have fitS : 1496 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have fitZ : 1528 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have fitSZ : 1496 + 64 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have accS (p : Val) (away : ¬ (pointSlot s 576 32).Contains p) : v.mem.read p = u.mem.read p := by
    rw [moved]
    exact h.scalar_store_frame u.mem 576 (words u) p (by decide) away
  have fromBefore (p : Val) (away : ¬ (stack s).Contains p) : v.mem.read p = s.mem.read p :=
    (accS p (fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent fitS p hit))).trans
      ((gate.changes p (fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent fitR p hit))).trans
        (h.lift_return_outside lifted p away))
  have vOrder : v.regs.get .r15 = s.rip + 0x1830#64 :=
    (loaded.preserved .r15 (by decide) (by decide) (by decide) (by decide)).trans gate.modulus
  have modulus := h.order_at curve vOrder (fun p hit => fromBefore p (fun stk => h.stackCode p ⟨stk,hit⟩))
  have loadedHashValue : (words v).value = hashValue s := by
    have eq := digest_preserved s.mem v.mem (hash s) h.hashRead.extent 0 (by change 0 + 32 ≤ 32; decide)
      (fun p hit => fromBefore p (fun stk => h.stackHash p ⟨stk,hit⟩))
    have base : (hash s).base + BitVec.ofNat 64 0 = s.regs.get .rsi := by simp [hash]
    rw [base] at eq
    rw [loaded.scalar, eq]
    rfl
  have reduced := reduce_order_effect v loaded.live modulus
  have reduce := h.reduce_stage 0x13b loaded.pc loaded.live vOrder
    ((past.append lead).keeps_code root (h.code .verify)) reduction_sites.1 reduction_sites.2.1
  have wPC : w.rip = s.rip + 0x166#64 := by rw [reduced.pc, loaded.pc, BitVec.add_assoc]; rfl
  have preserved (reg : GPR) (na : reg ≠ .rax) (nd : reg ≠ .rdx) (nc : reg ≠ .rcx) (ns : reg ≠ .rsi)
      (n8 : reg ≠ .r8) (n9 : reg ≠ .r9) (n10 : reg ≠ .r10) (n11 : reg ≠ .r11) : w.regs.get reg = u.regs.get reg :=
    (reduced.saved reg na nd nc ns n8 n9 n10 n11).trans (loaded.preserved reg n8 n9 n10 n11)
  have wSP := (preserved .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans gate.stack
  have saved := store_scalar_effect w 0x260#64 reduced.live
  have tail := path_replay store_scalar_sites.2.2 wPC
    (((widen_replay (past.append lead)).append reduce).keeps_code root (h.code .verify))
    ⟨root.code, root.separate⟩ (h.hash_store_grants reduced.live wSP) (saved.live.trans reduced.live)
  have written : t.mem = writeLimbs v.mem (pointSlot s 608 32).base (words w) := by
    rw [saved.memory, reduced.mem, point_slot_base, wSP]
    rfl
  have accZ (p : Val) (away : ¬ (pointSlot s 608 32).Contains p) : t.mem.read p = v.mem.read p := by
    rw [written]
    exact h.scalar_store_frame v.mem 608 (words w) p (by decide) away
  have footprint (p : Val) (away : ¬ (pointSlot s 576 64).Contains p) : t.mem.read p = u.mem.read p :=
    (accZ p (fun hit => away (Crypto.HMACSHA256.regionSlice_subset _ 1528 32 1496 64 h.stackRead.extent
      (by decide) (by decide) fitSZ p hit))).trans
    (accS p (fun hit => away (Crypto.HMACSHA256.regionSlice_subset _ 1496 32 1496 64 h.stackRead.extent
      (by decide) (by decide) fitSZ p hit)))
  refine ⟨t, _, ((widen_replay lead).append reduce).append (widen_replay tail),
    ⟨?_, ⟨?_, saved.live.trans reduced.live, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, footprint⟩, ?_,
    ⟨⟨atLoad,gate.stack,gate.live⟩,gate.hash,loaded.pc,loaded.live,vOrder,⟨wPC,wSP,reduced.live⟩,rfl⟩⟩
  · rw [saved.pc, wPC, BitVec.add_assoc]; rfl
  · rw [saved.registers, wSP]
  · rw [saved.registers, preserved .rbx (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), gate.output]
  · rw [saved.registers, preserved .r15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), gate.modulus]
  · intro p hit
    exact (footprint p (fun writes => h.stackCode p
      ⟨regionSlice_inside _ _ _ h.stackRead.extent fitSZ p writes,hit⟩)).trans
      ((gate.changes p (fun writes => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent fitR p writes,hit⟩)).trans
        (h.lift_return_outside lifted p (fun stk => h.stackCode p ⟨stk,hit⟩)))
  · rw [saved.registers, preserved .rbp (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), gate.verdict]
  · unfold localWord
    have apart := regionSlices_disjoint _ 1464 32 1496 64 h.stackRead.extent (by decide) fitSZ
    have eq := read_limbs_of_agreement u.mem t.mem _ (regionSlice_valid _ _ _ h.stackRead.extent fitR)
      (by decide : 32 ≤ 32) (fun p hit => footprint p (fun dst => apart p ⟨hit,dst⟩))
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans gate.firstScalar
  · unfold localWord
    have apart := regionSlices_disjoint _ 1496 32 1528 32 h.stackRead.extent (by decide) fitZ
    have eq := read_limbs_of_agreement v.mem t.mem _ (regionSlice_valid _ _ _ h.stackRead.extent fitS)
      (by decide : 32 ≤ 32) (fun p hit => accZ p (fun dst => apart p ⟨hit,dst⟩))
    refine (congrArg Crypto.P256.ModAdd.Words.value eq).trans ?_
    change (readLimbs v.mem (pointSlot s 576 32).base).value = _
    rw [moved, read_written_scalar, gate.secondScalar]
  · unfold localWord
    rw [written, read_written_scalar, reduced.value, loadedHashValue]
  · simp only [hashPrefixTrace, reducedTrace, List.length_append, parent_trace_length]
    change (4 + 8) + (8 + 4) + 4 ≤ 28
    decide

theorem Entry.hash_stage {s l u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (family s.rip) a s history u) (lifted : LiftReturned s l)
    (gate : STest s l u) (sGood : ¬ (sValue s = 0 ∨ halfOrder < sValue s)) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ HashPrepared s u t ∧ events.length ≤ 28 := by
  obtain ⟨t,events,replay,result,bound,_⟩ := h.hash_stage_observed curve past lifted gate sGood
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
