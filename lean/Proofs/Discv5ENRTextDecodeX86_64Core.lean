import Proofs.Discv5ENRTextDecodeX86_64PadReference
import Proofs.Discv5ENRTextDecodeX86_64Result

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def afterPrefixTrace (s : Cpu) : List Access :=
  lengthTrace s.rip (bodySize s) ++ if bodySize s % 4 = 1 then [] else
  validationTrace s.rip s.mem (bodyAddress s) (bodySize s) ++
    match (bodyBytes s).mapM alphabet with
    | none => []
    | some symbols =>
      let length := (groups symbols).length
      padTrace s.rip s.mem (bodyAddress s) (bodySize s) ++
        if padAllows s.mem (bodyAddress s) (bodySize s) then
          capacitySetupTrace s.rip (record s) ++ capacityTrace s.rip (size s).toNat length ++
            if (size s).toNat < 24+length then [] else
              decodeTrace s.rip (bodyAddress s) (record s+24#64) 0 0 (bodyBytes s) symbols ++
              publishTraceAt s.rip (record s) length
        else []

structure AfterPrefix (s u : Cpu) : Prop where
  memory : u.mem = initialSpills s
  source : u.regs.rbx = textStart s
  count : u.regs.r12 = count s
  recordReg : u.regs.rbp = record s
  stack : u.regs.rsp = s.regs.rsp-56#64
  invalidCode : u.regs.rax = 5#64
  stableBody : readBytes u.mem (bodyAddress s) (bodySize s) = bodyBytes s
  stableSize : u.mem.readN (record s) 8 = size s

structure ReadyToReturn (s t : Cpu) : Prop where
  memory : t.mem = returnedMemory s
  stack : t.regs.rsp = s.regs.rsp-56#64
  status : t.regs.rax = (result s).status

/-- Body reads during validation are stable across the spills. -/
theorem validation_trace_stable (base : Address) {a b : Mem} (p : Address) (n : Nat)
    (bytes : readBytes b p n = readBytes a p n) :
    validationTrace base b p n = validationTrace base a p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change b.read p :: readBytes b (p+1#64) n = a.read p :: readBytes a (p+1#64) n at bytes
    obtain ⟨head,tail⟩ := List.cons.inj bytes
    rw [validationTrace,validationTrace,head,ih (p+1#64) tail]

set_option maxHeartbeats 5000000 in
theorem run_after_prefix {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 16 u) (prep : AfterPrefix s u)
    (validPrefix : prefixMatches s = true) (large : 4 ≤ (count s).toNat) :
    ∃ t, Retires s.rip u (afterPrefixTrace s) t ∧ Cursor s.rip 89 t ∧ ReadyToReturn s t := by
  have enough : 4 ≤ u.regs.r12.toNat := by rw [prep.count]; exact large
  obtain ⟨a,ra,ca,ar,am⟩ := prepare_validation entry start enough
  rw [prep.count] at ra ca ar
  change Retires s.rip u (lengthTrace s.rip (bodySize s)) a at ra
  change Cursor s.rip (if bodySize s % 4 = 1 then 89 else 23) a at ca
  have aStatus : a.regs.rax = 5#64 := by rw [ar]; exact prep.invalidCode
  have aStack : a.regs.rsp = s.regs.rsp-56#64 := by rw [ar]; exact prep.stack
  have aRecord : a.regs.rbp = record s := by rw [ar]; exact prep.recordReg
  have aLeft : a.regs.r12.toNat = bodySize s := by
    rw [ar]
    change (count s-4#64).toNat = _
    rw [BitVec.toNat_sub_of_le large]
    rfl
  have aRead : a.regs.rbx = bodyAddress s := by
    rw [ar]
    change u.regs.rbx+4#64 = _
    rw [prep.source]
    rfl
  have payloadEq := payload_matches large validPrefix
  by_cases modBad : bodySize s % 4 = 1
  · have resultEq : result s = .invalidText := by simp [outcome_of_payload,payloadEq,modBad]
    refine ⟨a,?_,?_,?_⟩
    · simpa only [afterPrefixTrace,modBad,if_true,List.append_nil] using ra
    · simpa only [modBad,if_true] using ca
    · exact ⟨by simp [returnedMemory,resultEq,am,prep.memory],aStack,by rw [resultEq]; exact aStatus⟩
  rw [if_neg modBad] at ca
  have modGood : ¬ ((count s).toNat-4) % 4 = 1 := modBad
  rw [if_neg modGood] at ar
  have aIndex : a.regs.rcx = 0#64 := by rw [ar]; rfl
  have started : a.regs.rcx.toNat + bodySize s = a.regs.r12.toNat := by
    rw [aIndex,aLeft]
    exact Nat.zero_add _
  obtain ⟨b,rb,cb,bf⟩ := validation_loop entry (bodySize s) ca started
  have bodyAddr : loadedAddress a = bodyAddress s := by
    unfold loadedAddress
    rw [aRead,aIndex,BitVec.add_zero]
  rw [bodyAddr] at rb cb
  have bodyStable : readBytes a.mem (bodyAddress s) (bodySize s) = bodyBytes s := am.symm ▸ prep.stableBody
  rw [bodyStable] at cb
  rw [validation_trace_stable s.rip (bodyAddress s) (bodySize s) bodyStable] at rb
  cases parsed : (bodyBytes s).mapM alphabet with
  | none =>
    have invalid : result s = .invalidText := by simp [outcome_of_payload,payloadEq,modBad,parsed]
    refine ⟨b,?_,?_,?_⟩
    · simpa only [afterPrefixTrace,modBad,if_false,parsed,List.append_nil] using ra.trans rb
    · simpa only [parsed,Option.isSome_none,Bool.false_eq_true,if_false] using cb
    · exact ⟨by simp [returnedMemory,invalid,bf.mem,am,prep.memory],bf.rsp.trans aStack,
        by rw [invalid]; exact bf.rax.trans aStatus⟩
  | some symbols =>
    have len : (groups symbols).length = 3*(bodySize s)/4 := by
      rw [groups_length,map_alphabet_length parsed]
      unfold bodyBytes
      rw [Discv5.Copy.X86_64.readBytes_length]
    have bCount := (congrArg BitVec.toNat bf.r12).trans aLeft
    have bSmall : b.regs.r12.toNat < 2^62 := by
      rw [bCount,bodySize]
      have layout := entry.layout
      have space := entry.userExtent
      omega
    have ready : Cursor s.rip 41 b := by simpa [parsed] using cb
    obtain ⟨pad, padRun, padCursor, padFrame⟩ := pad_replay entry ready (bodyAddress s) (bodySize s)
      (bf.rbx.trans aRead) bCount
    have stable : readBytes b.mem (bodyAddress s) (bodySize s) = bodyBytes s := by rw [bf.mem]; exact bodyStable
    have obs := pad_observables_stable stable s.rip
    rw [obs.1] at padRun
    have checked := ra.trans (rb.trans padRun)
    by_cases padOK : padAllows s.mem (bodyAddress s) (bodySize s)
    case neg =>
      have noPad : ¬padAllows b.mem (bodyAddress s) (bodySize s) := fun h => padOK (obs.2.mp h)
      rw [if_neg noPad] at padCursor
      have dirty : ¬EthLibBridge.zeroUnused symbols := fun h => padOK ((pad_allows_iff parsed).mpr h)
      have failed : result s = .invalidText := by simp [outcome_of_payload,payloadEq,modBad,parsed,dirty]
      refine ⟨pad, ?_, padCursor, ?_⟩
      · simpa [afterPrefixTrace, modBad, parsed, padOK, List.append_assoc] using checked
      · exact ⟨by simp [returnedMemory, failed, padFrame.mem, bf.mem, am, prep.memory],
          padFrame.rsp.trans (bf.rsp.trans aStack), by rw [failed]; exact padFrame.rax.trans (bf.rax.trans aStatus)⟩
    have yesPad : padAllows b.mem (bodyAddress s) (bodySize s) := obs.2.mpr padOK
    rw [if_pos yesPad] at padCursor
    have canonical := (pad_allows_iff parsed).mp padOK
    obtain ⟨c,rc,cc,creg,carry,cmem⟩ := capacity_setup entry padCursor
      (by rw [padFrame.r12]; exact bSmall)
    have bRecord := padFrame.rbp.trans (bf.rbp.trans aRecord)
    have bStack := padFrame.rsp.trans (bf.rsp.trans aStack)
    have bMem := padFrame.mem.trans (bf.mem.trans am)
    have bSize : outputSize pad = size s := by
      unfold outputSize
      rw [bRecord,bMem,prep.stableSize]
    have neededEq : needed pad = (groups symbols).length := by rw [needed,padFrame.r12,bCount,len]
    rw [bRecord] at rc
    have xCapacity : c.regs.rdx = BitVec.ofNat 64 (size s).toNat-24#64 := by
      rw [creg,bSize,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rfl
    have xNeeded : c.regs.rcx = BitVec.ofNat 64 (groups symbols).length := by
      rw [creg,neededEq]
      rfl
    have fit : (groups symbols).length < 2^64 := by rw [len]; omega
    obtain ⟨d,rd,cd,dreg,dmem⟩ := check_capacity entry cc (size s).toNat (groups symbols).length
      (size s).isLt fit xCapacity xNeeded (by rwa [bSize] at carry)
    have fullMem : d.mem = u.mem := dmem.trans (cmem.trans bMem)
    by_cases smallOut : (size s).toNat < 24+(groups symbols).length
    · have resultEq : result s = .smallBuffer := by
        have low : ¬ 24+(groups symbols).length ≤ (size s).toNat := by omega
        simp [outcome_of_payload,payloadEq,modBad,parsed,canonical,low]
      rw [if_pos smallOut] at dreg cd
      refine ⟨d,?_,cd,?_⟩
      · simpa only [afterPrefixTrace,modBad,if_false,parsed,if_pos padOK,smallOut,if_true,List.append_nil,List.append_assoc] using
          checked.trans (rc.trans rd)
      · refine ⟨by simp [returnedMemory,resultEq,fullMem,prep.memory],?_,?_⟩
        · rw [dreg,creg]
          exact bStack
        · rw [resultEq,dreg,creg]
          rfl
    rw [if_neg smallOut] at dreg cd
    have body : DecodeReady s d := by
      refine ⟨fullMem.symm ▸ prep.stableBody,fullMem.trans prep.memory,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [dreg,creg]
        exact padFrame.rbx.trans (bf.rbx.trans aRead)
      · rw [dreg,creg]
        exact (congrArg BitVec.toNat padFrame.r12).trans bCount
      · rw [dreg,creg]
        exact congrArg (·+24#64) bRecord
      · rw [dreg,creg]
        exact bRecord
      · rw [dreg,creg]
        exact bStack
      · rw [dreg]
        rfl
      · rw [dreg]
        rfl
    have capacity : 24+(groups symbols).length ≤ (size s).toNat := by omega
    obtain ⟨t,rt,ct,mem,status,stack⟩ := write_decoded entry cd body large symbols parsed capacity
    have resultEq : result s = .decoded (groups symbols) := by
      simp [outcome_of_payload,payloadEq,modBad,parsed,canonical,capacity]
    refine ⟨t,?_,ct,?_⟩
    · simpa only [afterPrefixTrace,modBad,if_false,parsed,if_pos padOK,smallOut,List.append_assoc] using
        checked.trans (rc.trans (rd.trans rt))
    · exact ⟨by simp [returnedMemory,resultEq,mem],stack,by rw [resultEq]; exact status⟩

end Discv5.ENRTextDecode.X86_64
