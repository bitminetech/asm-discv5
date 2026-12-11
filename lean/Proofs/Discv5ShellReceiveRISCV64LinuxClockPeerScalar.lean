import Proofs.Discv5ShellReceiveRISCV64LinuxPeer
import Proofs.Discv5ShellNowLinuxRISCV64Concurrency

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellReceive.RISCV64.Linux (patchPut patchMemory)

set_option linter.unusedSimpArgs false

private def divuValue (left right : Address) : Address :=
  to_bits_truncate (l := 64) (if Sail.BitVec.toNatInt right == 0 then -1
    else Int.tdiv (Sail.BitVec.toNatInt left) (Sail.BitVec.toNatInt right))

private theorem runDIVU (s : Machine) (rf : Registers) (known : agrees s rf) :
    (executeScalar (.DIV (.Regidx 7, .Regidx 6, .Regidx 6, true))).run s =
      .ok (.Retire_Success ()) (GPR.t1.write s (divuValue (rf .t1) (rf .t2))) := by
  simp only [executeScalar, execute_DIV, divuValue, run_bind, run_pure,
    show (rX_bits (.Regidx 6)).run s = .ok (rf .t1) s from GPR.t1.run_read s _ (known .t1),
    show (rX_bits (.Regidx 7)).run s = .ok (rf .t2) s from GPR.t2.run_read s _ (known .t2),
    Bool.true_eq, if_true, Functions.not, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
  have writes : (wX_bits (.Regidx 6) (divuValue (rf .t1) (rf .t2))).run s =
    .ok () (GPR.t1.write s (divuValue (rf .t1) (rf .t2))) := GPR.t1.run_write s _
  unfold divuValue at writes
  rw [writes]
  rfl

def shiftRAM (s : Machine) (alter : Std.ExtHashMap Nat (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)) : Machine :=
  {s with mem := alter s.mem}

abbrev ClockRAM := Std.ExtHashMap Nat (BitVec 8)

structure ClockMorph (place : Placement) (initial : Machine) (alter : ClockRAM → ClockRAM) : Prop where
  metadata : ∀ m p, ¬place.ordinary p → (alter m)[p.toNat]? = m[p.toNat]?
  code : ∀ m v, (Discv5.ShellNow.LinuxRISCV64.code (pc initial)).Contains v →
    (alter m)[(place.backing v).toNat]? = m[(place.backing v).toNat]?
  stack : ∀ m v, (timespec (sp initial)).Contains v →
    (alter m)[(place.backing v).toNat]? = m[(place.backing v).toNat]?
  writes : ∀ m writes, clockWrites place (timespec (sp initial)).base writes (alter m) =
    alter (clockWrites place (timespec (sp initial)).base writes m)

theorem ClockMorph.peer {place : Placement} {initial : Machine} {a : Address}
    (entry : Entry place initial) (peer : Peer place initial a) (b : BitVec 8) :
    ClockMorph place initial (fun m => m.insert a.toNat b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m p metadata
    exact patchMemory (s := {initial with mem := m}) (fun h => metadata (h.symm ▸ peer.1))
  · intro m v inside
    exact patchMemory (s := {initial with mem := m}) (peer.2.1 v inside)
  · intro m v inside
    exact patchMemory (s := {initial with mem := m}) (fun alias => peer.2.2 ⟨v, inside, alias⟩)
  · intro m writes
    exact peer_clock_commute entry a b peer writes m

theorem shiftedClockKnown {s : Machine} {rf : Registers} (known : agrees s rf) (alter : ClockRAM → ClockRAM) :
    agrees (shiftRAM s alter) rf := by
  intro reg
  have value := known reg
  cases reg <;> exact value

theorem shiftedClockStable {place : Placement} {s owner : Machine} {alter : ClockRAM → ClockRAM}
    (permit : ClockMorph place owner alter) (stable : Stable place (pc owner) owner s) :
    Stable place (pc owner) (shiftRAM owner alter) (shiftRAM s alter) := by
  refine ⟨⟨stable.1.registers, stable.1.tags, stable.1.output, stable.1.counter, stable.1.choice⟩, ?_, ?_⟩
  · intro p metadata
    exact (permit.metadata s.mem p metadata).trans ((stable.2.1 p metadata).trans (permit.metadata owner.mem p metadata).symm)
  · intro v code
    exact (permit.code s.mem v code).trans ((stable.2.2 v code).trans (permit.code owner.mem v code).symm)

theorem ClockMorph.entry {place : Placement} {s : Machine} {alter : ClockRAM → ClockRAM}
    (permit : ClockMorph place s alter) (entry : Entry place s) : Entry place (shiftRAM s alter) := by
  have stable {t : Machine} (rel : Stable place (pc s) (shiftRAM s alter) t) : Stable place (pc s) s t := by
    refine ⟨⟨rel.1.registers, rel.1.tags, rel.1.output, rel.1.counter, rel.1.choice⟩, ?_, ?_⟩
    · exact fun p pinned => (rel.2.1 p pinned).trans (permit.metadata s.mem p pinned)
    · exact fun v text => (rel.2.2 v text).trans (permit.code s.mem v text)
  refine {entry with
    registers := ?_
    ram := {entry.ram with
      profile := fun t rel => entry.ram.profile t (stable rel)
      fetchRAM := fun t rel => entry.ram.fetchRAM t (stable rel)
      stackRAM := fun t rel => entry.ram.stackRAM t (stable rel)
      unmasked := fun t rel => entry.ram.unmasked t (stable rel)
      dataProfile := fun t rel => entry.ram.dataProfile t (stable rel) }}
  obtain ⟨rf, read⟩ := entry.registers
  exact ⟨rf, shiftedClockKnown read alter⟩

theorem clockPutShift (s : Machine) (alter : ClockRAM → ClockRAM) (reg : Register)
    (v : RegisterType reg) : put (shiftRAM s alter) reg v = shiftRAM (put s reg v) alter := rfl

private theorem clockWriteShift (reg : GPR) (s : Machine) (v : Address) (alter : ClockRAM → ClockRAM) :
    reg.write (shiftRAM s alter) v = shiftRAM (reg.write s v) alter := by
  cases reg <;> rfl

structure PairedStep (place : Placement) (entry s : Machine) (c : ClockCompletion)
    (i : Slot) (alter : ClockRAM → ClockRAM) (t : Machine) : Prop where
  native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t
  current : Replay place c (pc entry) (sp entry) (link entry) s
    [ordinaryObservation (pc entry) i s] t
  shifted : Replay place c (pc entry) (sp entry) (link entry) (shiftRAM s alter)
    [ordinaryObservation (pc entry) i s] (shiftRAM t alter)
  stable : Stable place (pc entry) entry t
  registers : ∃ rf, agrees t rf

private theorem bothWrite {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} {i : Slot} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial i rf s) (permit : ClockMorph place initial alter)
    (noTrap : i ≠ 4) (dst : GPR) (value : Address) (scratch : dst ≠ .ra)
    (step : let ready := put s .nextPC (straight (pc initial) i)
      (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ()) (dst.write ready value))
    (patched : let ready := put (shiftRAM s alter) .nextPC (straight (pc initial) i)
      (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ()) (dst.write ready value)) :
    ∃ t, PairedStep place initial s c i alter t := by
  let next := straight (pc initial) i
  let before := put s .nextPC next
  let wrote := dst.write before value
  let t := put wrote .PC next
  have atNext : wrote.regs.get? .nextPC = some next :=
    (dst.next_write before value).trans (read_put s .nextPC next)
  have live : Cursor place (shiftRAM initial alter) i rf (shiftRAM s alter) :=
    ⟨shiftedClockStable permit atSite.stable, shiftedClockKnown atSite.known alter, atSite.atPC⟩
  have shifted := replay_next (c := c) (permit.entry entry) i rf live noTrap next patched
    ((dst.next_write _ value).trans (read_put _ .nextPC next))
  have patchWrite : put (dst.write (put (shiftRAM s alter) .nextPC next) value) .PC next = shiftRAM t alter := by
    rw [clockPutShift, clockWriteShift, clockPutShift]
  have stable := ((atSite.stable.trans (put_stable s .nextPC next rfl)).trans
    (stable_same (dst.write_keeps before value scratch) (dst.mem_write before value))).trans
    (put_stable wrote .PC next rfl)
  refine ⟨t, ⟨retire_at _ i next atSite.atPC step atNext, replay_next entry i rf atSite noTrap next step atNext, ?_, stable,
    setReg rf dst value, putPC_agrees (agrees_write (putNext_agrees atSite.known _) dst value) _⟩⟩
  exact patchWrite ▸ shifted

private theorem loadPair {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} {i : Slot} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial i rf s) (permit : ClockMorph place initial alter)
    (noTrap : i ≠ 4) (dst : GPR) (scratch : dst ≠ .ra) (off : BitVec 12)
    (opcode : (siteAt i).scalar = .LOAD (off, .Regidx 2, .Regidx dst.number, false, 8))
    (grant : Granted place initial (ordinaryObservation (pc initial) i s)) :
    ∃ t, PairedStep place initial s c i alter t := by
  let addr := rf .stack + off.signExtend 64
  have stack : sp s = rf .stack := by
    have known : s.regs.get? .x2 = some (rf .stack) := atSite.known .stack
    simp only [sp, known, Option.getD_some]
  have observation : (ordinaryObservation (pc initial) i s).read = some (addr, 8) := by
    simp only [ordinaryObservation, opcode, stack, addr, show (8 : Int).toNat = 8 from rfl]
  obtain ⟨_, align, loan, _⟩ := grant.2.1 addr 8 observation
  let value := mappedBytes (stackView place s) addr 8
  have words : mappedBytes (stackView place (shiftRAM s alter)) addr 8 = value := by
    apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
    intro j hj
    exact congrArg (fun v => v.getD 0) (permit.stack s.mem _ (loan j hj))
  apply bothWrite (c := c) entry atSite permit noTrap dst value scratch
  · dsimp only
    rw [opcode]
    exact run_word entry.ram (atSite.stable.trans (put_stable s .nextPC _ rfl))
      rf (putNext_agrees atSite.known _) dst .stack off loan align
  · dsimp only
    rw [opcode]
    have live := (shiftedClockStable permit atSite.stable).trans (put_stable (shiftRAM s alter) .nextPC (straight (pc initial) i) rfl)
    have done := run_word (permit.entry entry).ram live rf
      (putNext_agrees (shiftedClockKnown atSite.known alter) _) dst .stack off loan align
    have bytes : mappedBytes (stackView place (put (shiftRAM s alter) .nextPC (straight (pc initial) i))) addr 8 = value := words
    exact bytes ▸ done


private theorem bothControl {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} {i : Slot} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial i rf s) (permit : ClockMorph place initial alter)
    (noTrap : i ≠ 4) (transfer : Bool) (target : Address)
    (step : let ready := put s .nextPC (straight (pc initial) i)
      (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ())
        (if transfer then put ready .nextPC target else ready))
    (patched : let ready := put (shiftRAM s alter) .nextPC (straight (pc initial) i)
      (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ())
        (if transfer then put ready .nextPC target else ready)) :
    ∃ t, PairedStep place initial s c i alter t := by
  let next := straight (pc initial) i
  let ready := put s .nextPC next
  let shifted := put (shiftRAM s alter) .nextPC next
  let old := if transfer then put ready .nextPC target else ready
  let new := if transfer then put shifted .nextPC target else shifted
  let ip := if transfer then target else next
  have oldNext : old.regs.get? .nextPC = some ip := by cases transfer <;> exact read_put _ .nextPC _
  have newNext : new.regs.get? .nextPC = some ip := by cases transfer <;> exact read_put _ .nextPC _
  have readyStable := atSite.stable.trans (put_stable s .nextPC next rfl)
  have stable : Stable place (pc initial) initial old := by
    cases transfer
    · exact readyStable
    · exact readyStable.trans (put_stable ready .nextPC target rfl)
  have regs : agrees old rf := by
    cases transfer
    · exact putNext_agrees atSite.known next
    · exact putNext_agrees (putNext_agrees atSite.known next) target
  have live : Cursor place (shiftRAM initial alter) i rf (shiftRAM s alter) :=
    ⟨shiftedClockStable permit atSite.stable, shiftedClockKnown atSite.known alter, atSite.atPC⟩
  have both : put new .PC ip = shiftRAM (put old .PC ip) alter := by
    unfold new old shifted ready
    cases transfer
    · change put (put (shiftRAM s alter) .nextPC next) .PC ip = _
      rw [clockPutShift, clockPutShift]
      rfl
    · change put (put (put (shiftRAM s alter) .nextPC next) .nextPC target) .PC ip = _
      rw [clockPutShift, clockPutShift, clockPutShift]
      rfl
  refine ⟨_, ⟨retire_at _ i ip atSite.atPC step oldNext, replay_next entry i rf atSite noTrap ip step oldNext,
    both ▸ replay_next (permit.entry entry) i rf live noTrap ip patched newNext,
    stable.trans (put_stable old .PC ip rfl), rf, putPC_agrees regs ip⟩⟩

private theorem branchPair {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial 7 rf s) (permit : ClockMorph place initial alter) :
    ∃ t, PairedStep place initial s c 7 alter t := by
  let ip := sitePC (pc initial) 7
  let target := ip + (30#13).signExtend 64
  have jump : target = sitePC (pc initial) 16 := by
    change pc initial + 18#64 + 30#64 = pc initial + 48#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access target 0 = 0#1 := jump ▸ site_halfword entry.codeAlignment 16
  apply bothControl entry atSite permit (by decide) ((rf .t0 == rf .zero) == false) target
  · dsimp only
    have atReady := (read_put_other s .nextPC .PC (straight (pc initial) 7) (by decide)).trans atSite.atPC
    have stable := atSite.stable.trans (put_stable s .nextPC (straight (pc initial) 7) rfl)
    exact run_branch _ rf (putNext_agrees atSite.known _) .t0 .zero false 30 ip atReady
      (fun _ => aligned) (entry.ram.profile _ stable).1
  · dsimp only
    have atReady := (read_put_other (shiftRAM s alter) .nextPC .PC (straight (pc initial) 7) (by decide)).trans atSite.atPC
    have stable := (shiftedClockStable permit atSite.stable).trans (put_stable (shiftRAM s alter) .nextPC (straight (pc initial) 7) rfl)
    exact run_branch _ rf (putNext_agrees (shiftedClockKnown atSite.known alter) _) .t0 .zero false 30 ip atReady
      (fun _ => aligned) ((permit.entry entry).ram.profile _ stable).1

private theorem returnPair {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial 17 rf s) (permit : ClockMorph place initial alter) :
    ∃ t, PairedStep place initial s c 17 alter t := by
  have saved : s.regs.get? .x1 = some (link initial) := by
    have orig : initial.regs.get? .x1 = some (link initial) := by
      obtain ⟨r, known⟩ := entry.registers
      have read : initial.regs.get? .x1 = some (r .ra) := known .ra
      simp [link, read]
    exact (atSite.stable.1.registers .x1 rfl).trans orig
  apply bothControl entry atSite permit (by decide) true (link initial)
  · dsimp only [Bool.true_eq, if_true]
    have atReady := (read_put_other s .nextPC .x1 (straight (pc initial) 17) (by decide)).trans saved
    have stable := atSite.stable.trans (put_stable s .nextPC (straight (pc initial) 17) rfl)
    have modes := entry.ram.profile _ stable
    exact run_link_return _ (link initial) _ atReady (read_put s .nextPC _)
      entry.returnAligned modes.1 modes.2.1
  · dsimp only [Bool.true_eq, if_true]
    have atReady := (read_put_other (shiftRAM s alter) .nextPC .x1 (straight (pc initial) 17) (by decide)).trans saved
    have stable := (shiftedClockStable permit atSite.stable).trans (put_stable (shiftRAM s alter) .nextPC (straight (pc initial) 17) rfl)
    have modes := (permit.entry entry).ram.profile _ stable
    exact run_link_return _ (link initial) _ atReady (read_put (shiftRAM s alter) .nextPC _)
      entry.returnAligned modes.1 modes.2.1

theorem ordinaryPair {place : Placement} {initial s : Machine} {c : ClockCompletion}
    {rf : Registers} (i : Slot) {alter : ClockRAM → ClockRAM}
    (entry : Entry place initial) (atSite : Cursor place initial i rf s) (permit : ClockMorph place initial alter)
    (noTrap : i ≠ 4) (granted : Granted place initial (ordinaryObservation (pc initial) i s)) :
    ∃ t, PairedStep place initial s c i alter t := by
  have casesI : ∀ i : Slot,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide +kernel
  rcases casesI i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply bothWrite entry atSite permit noTrap .stack (rf .stack + (-16#64)) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .stack .stack (-16)
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .stack .stack (-16)
  · apply bothWrite entry atSite permit noTrap .a0 (rf .zero + 1) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .a0 .zero 1
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a0 .zero 1
  · apply bothWrite entry atSite permit noTrap .a1 (rf .zero + rf .stack) (by decide)
    · exact run_binaryAdd _ _ (putNext_agrees atSite.known _) .a1 .zero .stack
    · exact run_binaryAdd _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a1 .zero .stack
  · apply bothWrite entry atSite permit noTrap .a7 (rf .zero + 113) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .a7 .zero 113
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a7 .zero 113
  · exact (noTrap rfl).elim
  · apply bothWrite entry atSite permit noTrap .t0 (rf .zero + rf .a0) (by decide)
    · exact run_binaryAdd _ _ (putNext_agrees atSite.known _) .t0 .zero .a0
    · exact run_binaryAdd _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .t0 .zero .a0
  · apply bothWrite entry atSite permit noTrap .a0 (rf .zero + 0) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .a0 .zero 0
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a0 .zero 0
  · exact branchPair entry atSite permit
  · exact loadPair entry atSite permit noTrap .t0 (by decide) 0 rfl granted
  · exact loadPair entry atSite permit noTrap .t1 (by decide) 8 rfl granted
  · apply bothWrite entry atSite permit noTrap .t2 (rf .zero + 1000) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .t2 .zero 1000
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .t2 .zero 1000
  · apply bothWrite entry atSite permit noTrap .a0 (rf .t0 * rf .t2) (by decide)
    · exact run_mul _ _ (putNext_agrees atSite.known _) .a0 .t0 .t2
    · exact run_mul _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a0 .t0 .t2
  · apply bothWrite entry atSite permit noTrap .t2 (((244#20 ++ 0#12).signExtend 64)) (by decide)
    · exact run_upper _ .t2 244
    · exact run_upper _ .t2 244
  · apply bothWrite entry atSite permit noTrap .t2 (rf .t2 + 576) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .t2 .t2 576
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .t2 .t2 576
  · apply bothWrite entry atSite permit noTrap .t1 (divuValue (rf .t1) (rf .t2)) (by decide)
    · exact runDIVU _ _ (putNext_agrees atSite.known _)
    · exact runDIVU _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _)
  · apply bothWrite entry atSite permit noTrap .a0 (rf .a0 + rf .t1) (by decide)
    · exact run_binaryAdd _ _ (putNext_agrees atSite.known _) .a0 .a0 .t1
    · exact run_binaryAdd _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .a0 .a0 .t1
  · apply bothWrite entry atSite permit noTrap .stack (rf .stack + 16) (by decide)
    · exact run_add _ _ (putNext_agrees atSite.known _) .stack .stack 16
    · exact run_add _ _ (putNext_agrees (shiftedClockKnown atSite.known alter) _) .stack .stack 16
  · exact returnPair entry atSite permit

end Discv5.ShellNow.LinuxRISCV64
