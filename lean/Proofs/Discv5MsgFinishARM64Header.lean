import Proofs.Discv5MsgFinishARM64Calls

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def headerInput (initial s : State) : State :=
  enterChild s (sitePC initial.pc 24) (headerTarget initial.pc)

private theorem header_branch {initial s : State} (entry : Entry initial) (ready : HeaderReady initial s) :
    Replay initial.pc (returnPC initial) s [plain initial.pc 23] (headerInput initial s) := by
  apply direct_call (j := 24) entry ready.cursor _ (-9164#64) rfl rfl
  change initial.pc + 92#64 + (-9164#64) = initial.pc - 9072#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

private theorem header_address_eq (s : State) :
    headerAddress s = destination s + BitVec.ofNat 64 25 := by
  unfold headerAddress typeAddress
  rw [BitVec.add_assoc]
  rfl

private theorem header_fit (s : State) : 25 + (header (length s)).length ≤ (output s).size := by
  change 25 + (header (length s)).length ≤ 24 + 1 + (header (length s)).length + (length s).toNat
  omega

theorem caller_link_exec {initial : State} (entry : Entry initial) {m : Memory}
    (frame : MemFrame initial m) (j : Site) :
    (sitePC initial.pc j).toNat % 4 = 0 ∧ m.canExec (sitePC initial.pc j) 4 = true :=
  ⟨(entry.callerImage j).1, (frame.execute _ _).trans (entry.callerImage j).2.1⟩

private theorem header_len {initial s : State} (ready : HeaderReady initial s) :
    Discv5.RLPHeader.ARM64.length (headerInput initial s) = length initial :=
  (write_other s 30 1 _ _ (by decide)).trans ready.len

private theorem header_tag {initial s : State} (ready : HeaderReady initial s) :
    Discv5.RLPHeader.ARM64.tag (headerInput initial s) = 0xc0#64 :=
  (write_other s 30 2 _ _ (by decide)).trans ready.tag

private theorem header_out {initial s : State} (ready : HeaderReady initial s) :
    (Discv5.RLPHeader.ARM64.output (headerInput initial s)) =
      ⟨headerAddress initial, (header (length initial)).length⟩ := by
  unfold Discv5.RLPHeader.ARM64.output Discv5.RLPHeader.ARM64.result
  have ptr := (write_other s 30 0 (sitePC initial.pc 24) (headerTarget initial.pc) (by decide)).trans ready.out
  change (headerInput initial s).readReg64 .x0 = headerAddress initial at ptr
  rw [ptr, header_len ready, header_tag ready]
  have agree : header (length initial) = Discv5.RLPHeader.reference (length initial) 0xc0#64 :=
    Discv5.RLPHeader.ethlibReference_eq _ _ (.inr rfl)
  rw [agree]

private theorem header_link (initial s : State) :
    Discv5.RLPHeader.ARM64.continuation (headerInput initial s) = sitePC initial.pc 24 :=
  write_same s 30 _ _ (by decide)

private theorem header_entry {initial s : State} (entry : Entry initial) (ready : HeaderReady initial s) :
    Discv5.RLPHeader.ARM64.Entry (headerInput initial s) := by
  let child := headerInput initial s
  have frame : MemFrame initial child.mem := ready.cursor.mem
  have out := header_out ready
  have live := caller_link_exec entry frame 24
  have cap := header_fit initial
  refine ⟨ready.cursor.live, header_live entry frame, ?_, ?_, ?_, header_code_valid entry, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [header_tag ready]
    exact .inr rfl
  · rw [out, header_address_eq]
    exact output_slice entry _ _ cap
  · rw [out, header_address_eq]
    have max := output_nowrap entry
    change (destination initial).toNat + (output initial).size < 2^64 at max
    change (destination initial + BitVec.ofNat 64 25).toNat + (header (length initial)).length < 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have small : (destination initial).toNat + 25 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt small]
    omega
  · rw [out, header_address_eq]
    intro a inCode inHeader
    exact entry.outputCode (headerCode initial) (by simp [code]) a inCode (output_slice_sub entry _ _ cap inHeader)
  · rw [out, header_address_eq]
    intro i fits
    change i < (header (length initial)).length at fits
    change child.mem.canWrite (destination initial + BitVec.ofNat 64 25 + BitVec.ofNat 64 i) 1 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact output_grant entry frame (25 + i) 1 (by omega)
  · change s.sp.toNat % 16 = 0
    rw [ready.cursor.sp]
    exact stack_aligned entry
  · exact (header_link initial s).symm ▸ live.1
  · rw [header_link]
    intro inside
    have h := inside.2
    change (sitePC initial.pc 24).toNat < (headerTarget initial.pc).toNat + 76 at h
    rw [site_toNat entry, header_target_nat entry] at h
    omega
  · exact (header_link initial s).symm ▸ live.2

def adaptHeader (e : RLPHeader.ARM64.Access) : Access :=
  ⟨e.pc, none, e.write.map (fun w => (w.1, 1))⟩

def headerTrace (s : State) : List Access :=
  let base := headerTarget s.pc
  let ptr := headerAddress s
  let value := length s
  let mark := RLPHeader.prefixByte value 0xc0
  (RLPHeader.ARM64.noWrite base [0, 4] ++
    if value.toNat ≤ 55 then
      RLPHeader.ARM64.noWrite base [8] ++ [⟨base + 12, some (ptr, mark)⟩, ⟨base + 16, none⟩]
    else RLPHeader.ARM64.noWrite base [20, 24, 28, 32, 36, 40, 44] ++
      [⟨base + 48, some (ptr, mark)⟩, ⟨base + 52, none⟩] ++
      RLPHeader.ARM64.loopTrace base (ptr + 1#64) value (RLPHeader.lengthBytes value)).map adaptHeader

private theorem header_first_bits {s : State} {e : RLPHeader.ARM64.Access}
    (found : e ∈ RLPHeader.ARM64.callTrace s) :
    ∃ off : Nat, off < 76 ∧ e.pc = s.pc + BitVec.ofNat 64 off := by
  open RLPHeader.ARM64 in
  have plain {offsets : List Nat} (fits : ∀ o ∈ offsets, o < 76)
      (h : e ∈ noWrite s.pc offsets) :
      ∃ off : Nat, off < 76 ∧ e.pc = s.pc + BitVec.ofNat 64 off := by
    obtain ⟨off, seen, rfl⟩ := List.mem_map.mp h
    exact ⟨off, fits off seen, rfl⟩
  open RLPHeader.ARM64 in
  have tail (n : Nat) (p : Address) (h : e ∈ loopTrace s.pc p (RLPHeader.ARM64.length s) n) :
      ∃ off : Nat, off < 76 ∧ e.pc = s.pc + BitVec.ofNat 64 off := by
    induction n generalizing p with
    | zero =>
      exact plain (by simp) h
    | succ n ih =>
      rcases List.mem_append.mp h with localEvents | rest
      · rcases List.mem_append.mp localEvents with beforeOps | writes
        · exact plain (by simp) beforeOps
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at writes
          rcases writes with rfl | rfl
          · exact ⟨64, by decide, rfl⟩
          · exact ⟨68, by decide, rfl⟩
      · exact ih _ rest
  unfold RLPHeader.ARM64.callTrace at found
  rcases List.mem_append.mp found with front | rest
  · exact plain (by simp) front
  · split at rest
    · rcases List.mem_append.mp rest with before | after
      · exact plain (by simp) before
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with rfl | rfl
        · exact ⟨12, by decide, rfl⟩
        · exact ⟨16, by decide, rfl⟩
    · rcases List.mem_append.mp rest with head | last
      · rcases List.mem_append.mp head with before | after
        · exact plain (by simp) before
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
          rcases after with rfl | rfl
          · exact ⟨48, by decide, rfl⟩
          · exact ⟨52, by decide, rfl⟩
      · exact tail _ _ last

private theorem observe_header (s : State) (i : Instr) (member : i ∈ RLPHeader.ARM64.instructions) :
    observe s i = adaptHeader (RLPHeader.ARM64.observe i s) := by
  simp only [RLPHeader.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem inline_header {caller base stop : Address} {s t : State} {trace : List RLPHeader.ARM64.Access}
    (run : RLPHeader.ARM64.Retires base s trace t)
    (inside : ∀ e ∈ trace, e.pc ≠ stop) :
    Replay caller stop s (trace.map adaptHeader) t := by
  induction run with
  | done => exact .done _
  | @next u mid final tail i live fetched member step _ _ rest ih =>
    have next := ih (fun e he => inside e (List.mem_cons_of_mem _ he))
    rw [← step] at next
    have noStop : u.pc ≠ stop := inside (RLPHeader.ARM64.observe i u) List.mem_cons_self
    have path : Replay caller stop u (observe u i :: tail.map adaptHeader) final :=
      .next live noStop fetched next
    simpa only [List.map_cons, observe_header _ _ member] using path

structure AfterHeader (initial current : State) : Prop where
  cursor : Cursor initial 24 current
  out : current.readReg64 .x0 = headerAddress initial + BitVec.ofNat 64 (header (length initial)).length
  scratchReg : current.readReg64 (.gpr 28) = scratch initial
  messageReg : current.readReg64 (.gpr 21) = destination initial
  lengthReg : current.readReg64 (.gpr 20) = length initial
  memory : current.mem = (initialized initial).writeBytes (headerAddress initial) (header (length initial))

theorem call_header {initial s : State} (callee : CheckedHeader) (entry : Entry initial)
    (ready : HeaderReady initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s (plain initial.pc 23 :: headerTrace initial) t ∧
      AfterHeader initial t ∧ (∀ e ∈ headerTrace initial, Granted initial e) := by
  let child := headerInput initial s
  have grant : RLPHeader.ARM64.Entry child := header_entry entry ready
  obtain ⟨t, run, returned, _⟩ := RLPHeader.ARM64.replay grant
  have member {e : RLPHeader.ARM64.Access} (seen : e ∈ RLPHeader.ARM64.callTrace child) :
      (headerCode initial).Contains e.pc := by
    obtain ⟨off, bound, pc⟩ := header_first_bits seen
    rw [pc]
    exact offset_in (header_code_valid entry) bound
  have closed : RLPHeader.ARM64.Completed child t (RLPHeader.ARM64.callTrace child) := by
    refine ⟨run, returned, ?_⟩
    intro e seen same
    have hit := member seen
    rw [same, header_link initial s] at hit
    exact grant.linkOutside ((header_link initial s).symm ▸ hit)
  have internal (e : RLPHeader.ARM64.Access) (seen : e ∈ RLPHeader.ARM64.callTrace child) :
      e.pc ≠ returnPC initial := by
    intro same
    exact entry.returnOutside _ (by simp [code]) (same ▸ member seen)
  have native := (header_branch entry ready).append (inline_header run internal)
  have calleeABI := callee.abi child t _ grant closed
  have post := callee.reference child t _ grant closed
  dsimp only at post
  rw [header_len ready, header_tag ready, header_out ready] at post
  have atPC : t.pc = sitePC initial.pc 24 := returned.trans (header_link initial s)
  have sp : t.sp = (stack initial).base := calleeABI.2.1.trans ready.cursor.sp
  have memory : t.mem = (initialized initial).writeBytes (headerAddress initial) (header (length initial)) :=
    post.1.trans (congrArg (fun m : Memory => m.writeBytes (headerAddress initial) (header (length initial))) ready.memory)
  have mf : MemFrame initial t.mem := by
    rw [post.1, header_address_eq]
    apply ready.cursor.mem.writeBytes
    intro i hi
    exact .inr (output_point entry 25 _ i (header_fit initial) hi)
  have childFrame : CoreFrame s child := core_write s 30 _ _ (by decide)
  have kept := calleeABI.2.2.2
  have registers (r : BitVec 5) (high : 7 ≤ r.toNat) :
      t.readReg64 (.gpr r) = child.readReg64 (.gpr r) := by
    change (if r == 31#5 then 0 else t.regs.read r) = (if r == 31#5 then 0 else child.regs.read r)
    rw [kept.registers r (.inr high)]
  have bodyFrame : CoreFrame child t := by
    refine ⟨?_, ?_⟩
    · change ambient (RLPHeader.ARM64.preservedEnv t) = ambient (RLPHeader.ARM64.preservedEnv child)
      exact congrArg ambient kept.ambient
    intro r stable
    exact registers r (by
      by_cases lower : 7 ≤ r.toNat
      · exact lower
      · exfalso
        have small : r.toNat < 7 := by omega
        have choices : ∀ q : BitVec 5, q.toNat < 7 → clobbered q = true := by decide +kernel
        rw [choices r small] at stable
        contradiction)
  have trace : (RLPHeader.ARM64.callTrace child).map adaptHeader = headerTrace initial := by
    have ptr : child.readReg64 .x0 = headerAddress initial :=
      (write_other s 30 0 _ _ (by decide)).trans ready.out
    unfold RLPHeader.ARM64.callTrace headerTrace
    rw [ptr, header_len ready, header_tag ready]
    rfl
  have safe := (callee.memorySafety child t _ grant closed).1
  have grants (e : Access) (listed : e ∈ headerTrace initial) : Granted initial e := by
    rw [← trace] at listed
    obtain ⟨nativeEvent, seen, rfl⟩ := List.mem_map.mp listed
    have allowed := safe nativeEvent seen
    refine ⟨(ready.cursor.mem.execute _ _).symm ▸ allowed.2.1, ?_, ?_, ?_⟩
    · intro i inside
      exact ⟨headerCode initial, by simp [code], allowed.1 i inside⟩
    · intro _ _ read
      contradiction
    · intro addr width writes j hj
      change nativeEvent.write.map (fun w => (w.1, 1)) = some (addr, width) at writes
      obtain ⟨pair, chosen, eq⟩ := Option.map_eq_some_iff.mp writes
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have zero : j = 0 := by omega
      subst j
      simp only [BitVec.add_zero]
      have facts := allowed.2.2 pair.1 pair.2 chosen
      have hit := facts.1
      rw [header_out ready, header_address_eq] at hit
      exact ⟨.inl (output_slice_sub entry _ _ (header_fit initial) hit),
        (ready.cursor.mem.write _ _).symm ▸ facts.2⟩
  rw [trace] at native
  exact ⟨t, native, ⟨⟨atPC, calleeABI.2.2.1, mf, sp,
    ready.cursor.frame.trans (childFrame.trans bodyFrame)⟩, post.2,
    (registers 28 (by decide)).trans ((write_other s 30 28 _ _ (by decide)).trans ready.scratchReg),
    (registers 21 (by decide)).trans ((write_other s 30 21 _ _ (by decide)).trans ready.messageReg),
    (registers 20 (by decide)).trans ((write_other s 30 20 _ _ (by decide)).trans ready.lengthReg), memory⟩, grants⟩

end Discv5.MsgFinish.ARM64
