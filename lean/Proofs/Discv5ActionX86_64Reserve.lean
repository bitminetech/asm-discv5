import Proofs.Discv5ActionX86_64Capacity

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills spill_one_less writeN_outside read_write_word offset_in withGap)

set_option maxRecDepth 9500
set_option maxHeartbeats 950000

theorem output_fit {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) : bufferHeader + used s + size s ≤ capacity s := by
  have fit := header_fit entry
  unfold available at space
  omega

theorem output_valid {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) : (Region.mk (output s) (size s)).Valid := by
  have own := buffer_valid entry
  have fit := output_fit entry space
  have sizeHeader := entry.requestHeader
  change (buffer s).toNat + capacity s ≤ 2^64 at own
  change (output s).toNat + size s ≤ 2^64
  unfold output
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show bufferHeader + used s < 2^64 by unfold actionHeader at sizeHeader; omega),
    Nat.mod_eq_of_lt (show (buffer s).toNat + (bufferHeader + used s) < 2^64 by unfold actionHeader at sizeHeader; omega)]
  omega

theorem output_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) : Span (loan s) (output s) (size s) :=
  group_span (buffer_valid entry) (output_fit entry space)

theorem region_subset {r q : Region} (span : Span r q.base q.size) :
    ∀ a, q.Contains a → r.Contains a := by
  intro a hit
  let i := a.toNat - q.base.toNat
  have geometry : q.base.toNat ≤ a.toNat ∧ a.toNat < q.base.toNat + q.size := hit
  have fit : i < q.size := by unfold i; omega
  have key : a = q.base + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have aBound := a.isLt
    have ib : i < 2^64 := by unfold i; omega
    have sum : q.base.toNat + i = a.toNat := by unfold i; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ib, sum, Nat.mod_eq_of_lt aBound]
  exact key ▸ span i fit

theorem AuthorityFrame.store {s : Cpu} {m : Mem} (frame : AuthorityFrame s m) {a value : Address}
    (owned : Span (stack s) a 8 ∨ Span (loan s) a 8) : AuthorityFrame s (m.writeSize .q a value) := by
  intro p offStack offLoan
  unfold Mem.writeSize
  rw [writeN_outside, frame p offStack offLoan]
  intro i within eq
  rcases owned with stackSpan | loanSpan
  · exact offStack (eq ▸ stackSpan i within)
  · exact offLoan (eq ▸ loanSpan i within)

theorem store_word {g : Grants} {extent : Nat} {initial u : Cpu} (entry : Entry g extent initial)
    (frame : AuthorityFrame initial u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC initial.rip i) (dst : Ea) (src : GPR) (n : Nat)
    (op : instructions[i]! = ⟨.mov .q (.mem dst) (.reg src), n⟩)
    (next : offsets[i]! + n = offsets[j]!) (unlocked : dst.lock = false)
    (a value : Address) (address : dst.addr u (sitePC initial.rip j) = a) (val : u.regs.get src = value) :
    Replay initial.rip (continuation initial) u [writeAccess initial i a]
      {u with mem := u.mem.writeSize .q a value, rip := sitePC initial.rip j} := by
  apply run_site entry frame i live here
  · rw [op, step_mov_mem_reg .q dst src live unlocked, here, adjacent _ i j n next, address]
    simp [Cpu.getReg, val]
  · simp [writeAccess, plain, observe, op, here, adjacent _ i j n next, address]

def reservedAddress (s : Cpu) : Cpu := registerAt (firstBranch s) .r13 (output s) (sitePC s.rip 19)

def updatedCount (s : Cpu) : Cpu :=
  let u := reservedAddress s
  let old := s.mem.readSize .q (countField s)
  arithmeticAt u .rcx (BitVec.ofNat 64 (used s + size s)) (sitePC s.rip 20)
    (Flags.add .q old s.regs.rdx u.flags)

def storedCount (s : Cpu) : Cpu :=
  {updatedCount s with
    mem := (spills s 6).writeSize .q (countField s) (BitVec.ofNat 64 (used s + size s))
    rip := sitePC s.rip 21 }

def firstArg (s : Cpu) : Cpu := registerAt (storedCount s) .rdi (output s) (sitePC s.rip 22)

def secondArg (s : Cpu) : Cpu := registerAt (firstArg s) .rsi s.regs.rdx (sitePC s.rip 23)

def entered (s : Cpu) : Cpu :=
  let u := secondArg s
  { u with
    regs := u.regs.set .rsp (spillAddress s 8)
    mem := u.mem.writeSize .q (spillAddress s 8) (resume s.rip)
    rip := target s.rip }

def reserveTrace (s : Cpu) : List Access :=
  [plain s 18, plain s 19, writeAccess s 20 (countField s), plain s 21, plain s 22, writeAccess s 23 (spillAddress s 8)]

theorem counted_frame {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    AuthorityFrame s (storedCount s).mem :=
  (private_frame entry 6 (by decide)).store (.inr (count_span entry))

theorem entered_frame {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    AuthorityFrame s (entered s).mem :=
  (counted_frame entry).store (.inl (spill_span entry (n := 8) (by decide) (by decide)))

theorem branch_live (s : Cpu) : (firstBranch s).ms = s.ms := comparison_live s

theorem address_live (s : Cpu) : (reservedAddress s).ms = s.ms := branch_live s

theorem count_live (s : Cpu) : (updatedCount s).ms = s.ms := address_live s

theorem stored_live (s : Cpu) : (storedCount s).ms = s.ms := count_live s

theorem argument_live (s : Cpu) : (secondArg s).ms = s.ms := stored_live s

theorem branch_frame {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    AuthorityFrame s (firstBranch s).mem := by
  have same : (firstBranch s).mem = spills s 6 := by
    dsimp only [firstBranch, comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
      readHeader, copiedArgs, withGap, Discv5.Bucket.X86_64.afterPush]
  exact same.symm ▸ private_frame entry 6 (by decide)

theorem reserve_address {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) :
    Replay s.rip (continuation s) (firstBranch s) [plain s 18] (reservedAddress s) := by
  have start : (firstBranch s).rip = sitePC s.rip 18 := by simp only [firstBranch, if_neg (Nat.not_lt_of_ge space)]
  have live := (branch_live s).trans entry.running
  have effect : step instructions[18]! (firstBranch s) = reservedAddress s := by
    change step ⟨.lea .q .r13 {base := some .r12, index := some .rcx, disp := 24}, 5⟩ (firstBranch s) = _
    refine (step_lea (s := firstBranch s) (len := 5) .q .r13 _ live rfl).trans ?_
    have next : (firstBranch s).rip + 5#64 = sitePC s.rip 19 := start ▸ adjacent s.rip 18 19 5 rfl
    have addr : buffer s + s.mem.readSize .q (countField s) + 24#64 = output s := by
      unfold output bufferHeader used
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
      ac_rfl
    change registerAt (firstBranch s) .r13
      (buffer s + s.mem.readSize .q (countField s) * 1#64 + 24#64) ((firstBranch s).rip + 5#64) = _
    rw [BitVec.mul_one, addr, next]
    rfl
  apply run_site (u := firstBranch s) entry (branch_frame entry) 18 live start (plain s 18) effect
  change (⟨(firstBranch s).rip, 5, none, none⟩ : Access) = _
  rw [start]
  rfl

theorem reserve_count {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (reservedAddress s) [plain s 19] (updatedCount s) := by
  have live := (address_live s).trans entry.running
  have effect : step instructions[19]! (reservedAddress s) = updatedCount s := by
    change step ⟨.bin .add .q (.reg .rcx) (.reg .rbp), 3⟩ (reservedAddress s) = _
    refine (step_add_reg_reg (s := reservedAddress s) (len := 3) .q .rcx .rbp live).trans ?_
    have next : (reservedAddress s).rip + 3#64 = sitePC s.rip 20 := adjacent s.rip 19 20 3 rfl
    have sum : s.mem.readSize .q (countField s) + s.regs.rdx = BitVec.ofNat 64 (used s + size s) := by
      rw [used, size, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      simp only [BitVec.setWidth_eq]
    simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]
    change arithmeticAt (reservedAddress s) .rcx (s.mem.readSize .q (countField s) + s.regs.rdx)
      ((reservedAddress s).rip + 3#64) (Flags.add .q (s.mem.readSize .q (countField s)) s.regs.rdx (reservedAddress s).flags) = _
    rw [next, sum]
    rfl
  exact run_site (u := reservedAddress s) entry (branch_frame entry) 19 live rfl (plain s 19) effect rfl

theorem reserve_store {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (updatedCount s) [writeAccess s 20 (countField s)] (storedCount s) := by
  have live := (count_live s).trans entry.running
  exact store_word (u := updatedCount s) entry (branch_frame entry) 20 21 live rfl {base := some .r12, disp := 16}
    .rcx 5 rfl rfl rfl (countField s) (BitVec.ofNat 64 (used s + size s))
    (by change buffer s + 0#64 + 16#64 = _; simp only [countField, BitVec.add_zero]) rfl

theorem reserve_arguments {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (storedCount s) [plain s 21, plain s 22] (secondArg s) := by
  have ready := counted_frame entry
  have live := (stored_live s).trans entry.running
  have first := register_move (u := storedCount s) entry ready 21 22 live rfl .rdi .r13 3 rfl rfl
  have second := register_move (u := firstArg s) entry ready 22 23 live rfl .rsi .rbp 3 rfl rfl
  exact first.append second

theorem reserve_call {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (secondArg s) [writeAccess s 23 (spillAddress s 8)] (entered s) := by
  have live := (argument_live s).trans entry.running
  have dst : (secondArg s).rip + 5#64 + (-6538#64) = target s.rip := target_at_call s.rip
  have next : (secondArg s).rip + 5#64 = resume s.rip := resume_at_call s.rip
  have canon : canonical ((secondArg s).rip + 5#64 + (-6538#64)) = true := by
    have hit : (childCode s).Contains (target s.rip) := by
      simpa using offset_in entry.childValid (i := 0) (by change 0 < 11; decide)
    exact dst.symm ▸ (entry.codeGrant _ (.inr hit)).2
  have effect : step instructions[23]! (secondArg s) = entered s := by
    change step ⟨.call (.rel (-6538#64)), 5⟩ (secondArg s) = _
    refine (step_call_rel (s := secondArg s) (len := 5) (-6538#64) live canon).trans ?_
    change { secondArg s with
      mem := (secondArg s).mem.writeSize .q (spillAddress s 7 - 8#64) ((secondArg s).rip + 5#64)
      regs := (secondArg s).regs.set .rsp (spillAddress s 7 - 8#64)
      rip := (secondArg s).rip + 5#64 + (-6538#64) } = _
    rw [dst, next, spill_one_less]
    rfl
  apply run_site (u := secondArg s) entry (counted_frame entry) 23 live rfl (writeAccess s 23 (spillAddress s 8)) effect
  change (⟨sitePC s.rip 23, 5, none, some (spillAddress s 7 - 8#64, 8)⟩ : Access) = _
  rw [spill_one_less]
  rfl

theorem reserve {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    Replay s.rip (continuation s) (firstBranch s) (reserveTrace s) (entered s) :=
  (reserve_address entry space).append ((reserve_count entry).append
    ((reserve_store entry).append ((reserve_arguments entry).append (reserve_call entry))))

end Discv5.Action.X86_64
