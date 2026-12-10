import Proofs.Discv5SetEndpointX86_64NextSite

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.unusedSimpArgs false

theorem self_patch (m : Mem) (a : Val) : PeerReadEq m (m.write a (m.read a)) := by
  intro p
  by_cases same : p = a
  · subst p; simp
  · simp [Mem.read_write_ne _ _ _ _ same]

theorem patch_unchanged {m : Mem} {a : Val} {b : BitVec 8} (h : PeerReadEq m (m.write a b)) : m.read a = b := by
  simpa using h a

theorem wrapper_step_write_frame {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (allowed : PeerInstruction i)
    (noWrite : ∀ p n, (observe s i).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k) :
    (step i s).mem.read a = s.mem.read a := by
  have memory := self_patch s.mem a
  have regs : s = {s with mem := s.mem} := rfl
  cases allowed with
  | plain ordinary _ => rw [ordinary.memEffect]
  | push r n =>
    exact patch_unchanged (peer_push r n regs memory live (noWrite _ _ rfl)).2
  | call d n =>
    exact patch_unchanged (peer_call d n regs memory live (noWrite _ _ rfl)).2
  | cmov cc dst src n =>
    exact patch_unchanged (peer_cmov cc dst src n regs memory).2
  | pop r n notSP =>
    simp only [step, Cpu.stopped, live, Cpu.popValue, Cpu.setReg, Cpu.setRipChecked,
      Cpu.setRip, Cpu.halt, Regs.set, Regs.get]
    repeat' first | rfl | split

theorem entry_step_write_frame {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (allowed : EntryPeerInstruction i)
    (noWrite : ∀ p n, (Discv5.EntrySet.X86_64.observe s i).write = some (p,n) →
      ∀ k < n, a ≠ p + BitVec.ofNat 64 k) :
    (step i s).mem.read a = s.mem.read a := by
  have memory := self_patch s.mem a
  have regs : s = {s with mem := s.mem} := rfl
  cases allowed with
  | plain ordinary _ => rw [ordinary.memEffect]
  | push r n => exact patch_unchanged (peer_push r n regs memory live (noWrite _ _ rfl)).2
  | call d n => exact patch_unchanged (peer_call d n regs memory live (noWrite _ _ rfl)).2
  | storeQ ea src n unlocked => exact patch_unchanged (peer_store .q ea src n regs memory live unlocked (noWrite _ _ rfl)).2
  | storeB ea src n unlocked => exact patch_unchanged (peer_store .b ea src n regs memory live unlocked (noWrite _ _ rfl)).2
  | incMem ea n unlocked =>
    apply patch_unchanged (peer_inc_mem ea n regs memory live unlocked ?_).2
    intro k fit eq
    exact noWrite _ _ rfl k fit eq.symm
  | decMem ea n unlocked =>
    apply patch_unchanged (peer_dec_mem ea n regs memory live unlocked ?_).2
    intro k fit eq
    exact noWrite _ _ rfl k fit eq.symm
  | pop r n notSP =>
    simp only [step, Cpu.stopped, live, Cpu.popValue, Cpu.setReg, Cpu.setRipChecked,
      Cpu.setRip, Cpu.halt, Regs.set, Regs.get]
    repeat' first | rfl | split
  | cmpRM _ _ _ =>
    simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | cmpMR _ _ _ =>
    simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | imulReg _ _ _ _ =>
    simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | imulMem _ _ _ _ =>
    simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | unaryReg _ _ _ =>
    simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split

theorem copy_step_write_frame {base : Val} {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (clear : s.flags.df = false)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i)
    (noWrite : ∀ p, (Discv5.Copy.X86_64.observe s i).write = some p → a ≠ p) :
    (step i s).mem.read a = s.mem.read a := by
  have member : i ∈ Discv5.Copy.X86_64.instructions := by
    unfold Discv5.Copy.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact Discv5.Copy.X86_64.decode_member fetched
    · contradiction
  simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [Discv5.Copy.X86_64.loadCounter,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,
      Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
  · by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live zero]
    · have apart : a ≠ s.regs.rdi := by
        apply noWrite s.regs.rdi
        simp only [Discv5.Copy.X86_64.observe,Discv5.Copy.X86_64.copyBytes]
        split <;> simp_all
      rw [Discv5.Copy.X86_64.iteration _ live clear zero]
      exact Mem.read_write_ne _ _ _ _ apart
  · simp [Discv5.Copy.X86_64.setResult,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,
      Regs.set,Cpu.writeOperand,Cpu.readOperand,wellFormed2,Operand.isMem,Cpu.halt]
  · simp [Discv5.Copy.X86_64.ret,step,Cpu.stopped,live,Cpu.popValue,Cpu.setRipChecked,
      Cpu.setReg,Regs.set,Cpu.halt,Regs.get]
    split <;> rfl

def entryWritesAway (a : Val) : Discv5.EntrySet.X86_64.Event → Prop
  | .caller e => ∀ p n, e.write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k
  | .copy e => ∀ p, e.write = some p → a ≠ p

theorem copy_retires_write_frame {base stop : Val} {s t : Cpu} {a : Val}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires base stop s events t) (clear : s.flags.df = false)
    (away : ∀ e ∈ events, ∀ p, e.write = some p → a ≠ p) : t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | @next state final instr tail live running fetched rest ih =>
    have head : ∀ p, (Discv5.Copy.X86_64.observe state instr).write = some p → a ≠ p := by
      intro p write
      exact away _ (by simp) p write
    have nextClear := (Discv5.Copy.X86_64.Retires.next live running fetched (.done _)).forward clear
    have tailAway : ∀ e ∈ tail, ∀ p, e.write = some p → a ≠ p := by
      intro e member p write
      exact away e (by simp [member]) p write
    exact (ih nextClear tailAway).trans (copy_step_write_frame live clear fetched head)

theorem entry_replay_write_frame {base stop : Val} {s t : Cpu} {a : Val}
    {events : List Discv5.EntrySet.X86_64.Event}
    (run : Discv5.EntrySet.X86_64.Replay base stop s events t) (clear : s.flags.df = false)
    (away : ∀ e ∈ events, entryWritesAway a e) : t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | @next state final tail i live running pc fetched rest ih =>
    have head : entryWritesAway a (.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i))) :=
      away _ (by simp)
    have tailAway : ∀ e ∈ tail, entryWritesAway a e := by
      intro e member
      exact away e (by simp [member])
    have nextClear := ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _
      (Discv5.EntrySet.X86_64.own_ordinary i)).2.2.1).trans clear
    exact (ih nextClear tailAway).trans
      (entry_step_write_frame live (entry_instructions_peer (entry_fetch_member fetched)) head)
  | @copy state mid final tail copied i site pc link native rest ih =>
    have childAway : ∀ e ∈ copied, ∀ p, e.write = some p → a ≠ p := by
      intro e member p write
      have grant := away (.copy e) (by simp [member])
      exact grant p write
    have tailAway : ∀ e ∈ tail, entryWritesAway a e := by
      intro e member
      exact away e (List.mem_append_right _ member)
    have childFrame := copy_retires_write_frame native.1 clear childAway
    have nextClear := native.1.forward clear
    exact (ih nextClear tailAway).trans childFrame

theorem entry_granted_return_away {g : Discv5.EntrySet.X86_64.Grants} {s : Cpu} {a : Val}
    {event : Discv5.EntrySet.X86_64.Event}
    (entry : Discv5.EntrySet.X86_64.Entry g s) (inReturn : (Discv5.EntrySet.X86_64.returnSlot s).Contains a)
    (grant : Discv5.EntrySet.X86_64.Granted g s event) : entryWritesAway a event := by
  cases event with
  | caller e =>
    intro p n write k fit same
    obtain ⟨region,member,inside⟩ := grant.2.2 p n write
    have hit := (inside k fit).1
    rw [← same] at hit
    simp only [Discv5.EntrySet.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact entry.stackApart _ (by simp) _ hit inReturn
    · exact entry.tableApart _ (by simp) _ hit inReturn
  | copy e =>
    intro p write same
    obtain ⟨region,member,inside,_,_⟩ := grant.2.2 p write
    rw [← same] at inside
    simp only [Discv5.EntrySet.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact entry.stackApart _ (by simp) _ inside inReturn
    · exact entry.tableApart _ (by simp) _ inside inReturn

theorem entry_prefix_return_word {g : Discv5.EntrySet.X86_64.Grants} {s t mid : Cpu}
    {events before after : List Discv5.EntrySet.X86_64.Event}
    (entry : Discv5.EntrySet.X86_64.Entry g s)
    (done : Discv5.EntrySet.X86_64.Completed s t events)
    (run : Discv5.EntrySet.X86_64.Replay s.rip (Discv5.EntrySet.X86_64.continuation s) s before mid)
    (splitTrace : events = before ++ after) :
    mid.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have grants := _root_.X86_64.discv5_entry_set.equal.memorySafety g s t events entry done
  change mid.mem.readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8
  apply Discv5.IPLAN.X86_64.readN_eq
  intro k fit
  let a := s.regs.rsp + BitVec.ofNat 64 k
  have hit : (Discv5.EntrySet.X86_64.returnSlot s).Contains a := by
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [Discv5.EntrySet.X86_64.readRegions])) fit
  apply entry_replay_write_frame run entry.directionClear
  intro e member
  apply entry_granted_return_away entry hit
  exact grants e (by rw [splitTrace]; simp [member])

theorem store_step_write_frame {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (leaf : (Discv5.StoreBE.X86_64.observe s i).leaf = true)
    (noWrite : ∀ p, (Discv5.StoreBE.X86_64.observe s i).write = some p → a ≠ p) :
    (step i s).mem.read a = s.mem.read a := by
  have member := store_observed_member leaf
  simp only [Discv5.StoreBE.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (have memory := self_patch s.mem a
       have regs : s = {s with mem := s.mem} := rfl
       apply patch_unchanged (peer_store .b {base := some .rdi} .rax 2 regs memory live rfl ?_).2
       intro k fit
       have zero : k = 0 := by change k < 1 at fit; omega
       subst k
       have apart := noWrite s.regs.rdi (by rfl)
       simpa [Ea.addr,Ea.offset,Cpu.segBase,Regs.get] using apart)
    | (simp only [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
        Cpu.halt, Cpu.readMem, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
        Bool.false_and, Bool.false_or, Bool.not_false, Cpu.popValue, Regs.get, Regs.set]
       repeat' first | rfl | split)

theorem store_retires_write_frame {base : Val} {s t : Cpu} {a : Val}
    {events : List Discv5.StoreBE.X86_64.Observation}
    (run : Discv5.StoreBE.X86_64.Retires base events s t)
    (leaf : ∀ e ∈ events, e.leaf = true)
    (away : ∀ e ∈ events, ∀ p, e.write = some p → a ≠ p) : t.mem.read a = s.mem.read a := by
  induction run with
  | stop => rfl
  | @next state final instr tail live fetched rest ih =>
    have headLeaf := leaf (Discv5.StoreBE.X86_64.observe state instr) (by simp)
    have headAway : ∀ p, (Discv5.StoreBE.X86_64.observe state instr).write = some p → a ≠ p := by
      intro p write
      exact away _ (by simp) p write
    have tailLeaf : ∀ e ∈ tail, e.leaf = true := by intro e member; exact leaf e (by simp [member])
    have tailAway : ∀ e ∈ tail, ∀ p, e.write = some p → a ≠ p := by
      intro e member p write
      exact away e (by simp [member]) p write
    exact (ih tailLeaf tailAway).trans (store_step_write_frame live headLeaf headAway)

def writesAway (a : Val) (event : Event) : Prop :=
  ∀ p n, (eventAccess event).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k

theorem granted_return_away {g : Grants} {s : Cpu} {a : Val} {event : Event}
    (entry : Entry g s) (inReturn : (returnSlot s).Contains a)
    (grant : EventGranted g s event) : writesAway a event := by
  intro p n write k fit same
  obtain ⟨region,member,inside⟩ := grant.2.2 p n write
  have hit := (inside k fit).1
  rw [← same] at hit
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact entry.stackApart _ (by simp) _ hit inReturn
  · exact entry.tableApart _ (by simp) _ hit inReturn

theorem nested_entry_writes_away {a : Val} {event : Discv5.EntrySet.X86_64.Event}
    (away : writesAway a (.entrySet event)) : entryWritesAway a event := by
  cases event with
  | caller e => exact away
  | copy e =>
    intro p write
    have h := away p 1 (by simp [eventAccess,write]) 0 (by decide)
    simpa using h

theorem nested_store_writes_away {a : Val} {event : Discv5.StoreBE.X86_64.Observation}
    (away : writesAway a (.storeBE event)) : ∀ p, event.write = some p → a ≠ p := by
  intro p write
  have h := away p 1 (by simp [eventAccess,write]) 0 (by decide)
  simpa using h

theorem wrapper_replay_write_frame {g : Grants} {base stop : Val} {s t : Cpu} {a : Val}
    {events : List Event} (run : Replay g base stop s events t) (clear : s.flags.df = false)
    (away : ∀ e ∈ events, writesAway a e) : t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | @next state final tail i live running pc fetched rest ih =>
    have head : writesAway a (.caller (observe state (instructionAt i))) := away _ (by simp)
    have tailAway : ∀ e ∈ tail, writesAway a e := by intro e member; exact away e (by simp [member])
    have nextClear := ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)).2.2.1).trans clear
    have frame := wrapper_step_write_frame live (wrapper_instructions_peer (wrapper_fetch_member fetched)) head
    exact (ih nextClear tailAway).trans frame
  | @entrySet state mid final tail child i site pc link ready native rest ih =>
    have childAway : ∀ e ∈ child, entryWritesAway a e := by
      intro e member
      exact nested_entry_writes_away (away (.entrySet e) (by simp [member]))
    have tailAway : ∀ e ∈ tail, writesAway a e := by intro e member; exact away e (List.mem_append_right _ member)
    have frame := entry_replay_write_frame native.1 clear childAway
    have nextClear := Discv5.EntrySet.X86_64.endpoint_replay_clear native.1 clear
    exact (ih nextClear tailAway).trans frame
  | @storeBE state mid final tail child pc link ready native rest ih =>
    have childAway : ∀ e ∈ child, ∀ p, e.write = some p → a ≠ p := by
      intro e member
      exact nested_store_writes_away (away (.storeBE e) (by simp [member]))
    have tailAway : ∀ e ∈ tail, writesAway a e := by intro e member; exact away e (List.mem_append_right _ member)
    have leaf : ∀ e ∈ child, e.leaf = true := by
      intro e member
      exact ((_root_.X86_64.discv5_store_be.equal.memorySafety _ state mid child ready native).1 e member).1
    have frame := store_retires_write_frame native.retires leaf childAway
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi _ state mid child ready native).2.1
    have nextClear := (congrArg (fun x => x.2.2.2.2.2.1) preserved).trans clear
    exact (ih nextClear tailAway).trans frame

theorem wrapper_prefix_return_word {g : Grants} {s t mid : Cpu}
    {events before after : List Event}
    (entry : Entry g s) (done : Completed g s t events)
    (run : Replay g s.rip (continuation s) s before mid)
    (splitTrace : events = before ++ after) :
    mid.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have grants := completed_granted entry done
  change mid.mem.readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8
  apply Discv5.IPLAN.X86_64.readN_eq
  intro k fit
  let a := s.regs.rsp + BitVec.ofNat 64 k
  have hit : (returnSlot s).Contains a := by
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions])) fit
  apply wrapper_replay_write_frame run entry.directionClear
  intro e member
  apply granted_return_away entry hit
  exact grants e (by rw [splitTrace]; simp [member])

theorem entry_ret_effect {g : Discv5.EntrySet.X86_64.Grants} {initial u : Cpu}
    (entry : Discv5.EntrySet.X86_64.Entry g initial) (live : u.ms = none)
    (sp : u.regs.rsp = initial.regs.rsp)
    (word : u.mem.readSize .q initial.regs.rsp = Discv5.EntrySet.X86_64.continuation initial) :
    (step (Discv5.EntrySet.X86_64.instructionAt 80) u).rip = Discv5.EntrySet.X86_64.continuation initial ∧
      (step (Discv5.EntrySet.X86_64.instructionAt 80) u).regs.rsp = initial.regs.rsp + 8#64 := by
  have canonical : X86.canonical (u.readMem .q (u.regs.get .rsp)) = true := by
    change X86.canonical (u.mem.readSize .q u.regs.rsp) = true
    rw [sp,word]
    exact entry.returnCanonical
  change (step ⟨.ret,1⟩ u).rip = _ ∧ (step ⟨.ret,1⟩ u).regs.rsp = _
  rw [step_ret_taken live canonical]
  simp [Cpu.setReg,Cpu.readMem,Value.writeView_q,Regs.get,Regs.set,sp,word,Cpu.setRip]

theorem wrapper_ret_effect {g : Grants} {initial u : Cpu}
    (entry : Entry g initial) (live : u.ms = none) (sp : u.regs.rsp = initial.regs.rsp)
    (word : u.mem.readSize .q initial.regs.rsp = continuation initial) :
    (step (instructionAt 59) u).rip = continuation initial ∧
      (step (instructionAt 59) u).regs.rsp = initial.regs.rsp + 8#64 := by
  have canonical : X86.canonical (u.readMem .q (u.regs.get .rsp)) = true := by
    change X86.canonical (u.mem.readSize .q u.regs.rsp) = true
    rw [sp,word]
    exact entry.returnCanonical
  change (step ⟨.ret,1⟩ u).rip = _ ∧ (step ⟨.ret,1⟩ u).regs.rsp = _
  rw [step_ret_taken live canonical]
  simp [Cpu.setReg,Cpu.readMem,Value.writeView_q,Regs.get,Regs.set,sp,word,Cpu.setRip]

end Discv5.SetEndpoint.X86_64
