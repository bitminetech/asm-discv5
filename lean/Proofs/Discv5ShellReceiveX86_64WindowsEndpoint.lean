import Proofs.Discv5ShellReceiveX86_64WindowsReady
import Equal.Discv5ShellEndpointX86_64Windows

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem input_region {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (offset size : Nat)
    (openSlot : offset < 304) (fits : offset + size ≤ 304) :
    let sub : Region := ⟨(stack owner).base + BitVec.ofNat 64 offset, size⟩
    sub.Valid ∧ ∀ a, sub.Contains a → (stack owner).Contains a := by
  have outer := entry.regionsValid (stack owner) (by simp [ownerWrites])
  change (stack owner).base.toNat + 304 ≤ 2^64 at outer
  have address : ((stack owner).base + BitVec.ofNat 64 offset).toNat = (stack owner).base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    exact Nat.mod_eq_of_lt (by omega)
  change ((stack owner).base + BitVec.ofNat 64 offset).toNat + size ≤ 2^64 ∧
    ∀ a : Val, ((stack owner).base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
      a.toNat < ((stack owner).base + BitVec.ofNat 64 offset).toNat + size →
        (stack owner).base.toNat ≤ a.toNat ∧ a.toNat < (stack owner).base.toNat + 304
  rw [address]
  exact ⟨by omega, fun _ h => ⟨by omega, by omega⟩⟩

private theorem output_region {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) :
    let sub : Region := ⟨(event owner).base + 16, 32⟩
    sub.Valid ∧ ∀ a, sub.Contains a → (event owner).Contains a := by
  have outer := entry.regionsValid (event owner) (by simp [ownerWrites])
  change (event owner).base.toNat + 1336 ≤ 2^64 at outer
  have address : ((event owner).base + 16#64).toNat = (event owner).base.toNat + 16 := by
    rw [BitVec.toNat_add]
    change ((event owner).base.toNat + 16) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  change ((event owner).base + 16#64).toNat + 32 ≤ 2^64 ∧
    ∀ a : Val, ((event owner).base + 16#64).toNat ≤ a.toNat ∧
      a.toNat < ((event owner).base + 16#64).toNat + 32 →
        (event owner).base.toNat ≤ a.toNat ∧ a.toNat < (event owner).base.toNat + 1336
  rw [address]
  exact ⟨by omega, fun _ h => ⟨by omega, by omega⟩⟩

theorem endpoint_entry {g api table socket deadline owner child}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner child)
    (live : child.ms = none) (pc : child.rip = endpointPC owner.rip)
    (sp : child.regs.rsp = localBase owner - 8#64)
    (source : child.regs.rdi = localBase owner + 48)
    (output : child.regs.rsi = (event owner).base + 16)
    (link : resume child = owner.rip + 0xc8) :
    Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ child := by
  let code : Region := ⟨endpointPC owner.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
  let wrapper : Region := ⟨owner.rip, body.length⟩
  have codeLinked : code ∈ linkedCode owner := by simp [code, linkedCode]
  have wrapperLinked : wrapper ∈ linkedCode owner := by simp [wrapper, linkedCode, codeRegions]
  have codeValid := entry.regionsValid code (by simp [codeLinked])
  have wrapperValid := entry.regionsValid wrapper (by simp [wrapperLinked])
  have atReturn : wrapper.Contains (resume child) := by
    rw [link]
    exact offset_in wrapperValid (i := 0xc8) (by change 0xc8 < body.length; decide)
  have sourceBase : child.regs.rdi = (stack owner).base + BitVec.ofNat 64 104 := by
    rw [source]
    change owner.regs.rsp - 248#64 + 48#64 = owner.regs.rsp - 304#64 + 104#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stackBase : child.regs.rsp = (stack owner).base + BitVec.ofNat 64 48 := by
    rw [sp]
    change owner.regs.rsp - 248#64 - 8#64 = owner.regs.rsp - 304#64 + 48#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have srcRegion : Discv5.ShellEndpoint.X86_64.inputRegion child =
      ⟨(stack owner).base + BitVec.ofNat 64 104, 24⟩ := by
    change (⟨child.regs.rdi, 24⟩ : Region) = _
    rw [sourceBase]
  have retRegion : Discv5.ShellEndpoint.X86_64.returnSlot child =
      ⟨(stack owner).base + BitVec.ofNat 64 48, 8⟩ := by
    change (⟨child.regs.rsp, 8⟩ : Region) = _
    rw [stackBase]
  have outRegion : Discv5.ShellEndpoint.X86_64.outputRegion child =
      ⟨(event owner).base + 16, 32⟩ := by
    change (⟨child.regs.rsi, 32⟩ : Region) = _
    rw [output]
  have childCode : Discv5.ShellEndpoint.X86_64.code .windows child = code := by
    unfold Discv5.ShellEndpoint.X86_64.code
    rw [pc]
  have separated : ¬code.Contains (resume child) := by
    intro hit
    have after := atReturn.1
    change owner.rip.toNat ≤ (resume child).toNat at after
    have before := hit.2
    change (resume child).toNat < (endpointPC owner.rip).toNat +
      (Discv5.ShellEndpoint.X86_64.image .windows).length at before
    rw [endpointPC, BitVec.toNat_sub_of_le entry.codeRoom] at before
    change (resume child).toNat < owner.rip.toNat - 0x3c0 +
      (Discv5.ShellEndpoint.X86_64.image .windows).length at before
    have room := entry.codeRoom
    have len : (Discv5.ShellEndpoint.X86_64.image .windows).length ≤ 0x3c0 := by decide
    omega
  have direction : child.regs.rsp.toNat % 16 = 8 := by
    rw [sp, localBase, BitVec.sub_sub, BitVec.toNat_sub_of_le (by
      change 256 ≤ owner.regs.rsp.toNat
      have := entry.stackRoom
      omega)]
    have := entry.stackRoom
    have := entry.stackAlignment
    change (owner.regs.rsp.toNat - 256) % 16 = 8
    omega
  obtain ⟨srcValid, srcSubset⟩ := input_region entry 104 24 (by decide) (by decide)
  obtain ⟨retValid, retSubset⟩ := input_region entry 48 8 (by decide) (by decide)
  obtain ⟨outValid, outSubset⟩ := output_region entry
  refine ⟨?_, live, childCode.symm ▸ codeValid, srcRegion.symm ▸ srcValid, outRegion.symm ▸ outValid,
    retRegion.symm ▸ retValid, direction, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Discv5.ShellEndpoint.X86_64.ImageLoaded Discv5.ShellEndpoint.X86_64.memoryImage
    rw [pc]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi fit
      simp only [List.getElem_map, List.getElem_range]
      have found : i < (Discv5.ShellEndpoint.X86_64.memoryImage .windows (endpointPC owner.rip) owner.mem).length := by
        simpa [Discv5.ShellEndpoint.X86_64.memoryImage] using fit
      have imageWord := congrArg (fun bytes : List UInt8 => bytes[i]!) entry.endpointLoaded
      change (Discv5.ShellEndpoint.X86_64.memoryImage .windows (endpointPC owner.rip) owner.mem)[i]! =
        (Discv5.ShellEndpoint.X86_64.image .windows)[i]! at imageWord
      rw [getElem!_pos _ i found, getElem!_pos _ i fit] at imageWord
      rw [stable]
      · simpa only [Discv5.ShellEndpoint.X86_64.memoryImage, List.getElem_map, List.getElem_range] using imageWord
      · intro target owned
        exact entry.immutable code (by simp [codeLinked]) target owned _ (offset_in codeValid fit)
  · rw [sp, BitVec.sub_add_cancel]
    have readable := (local_read entry 0 1 (by decide)).2 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readable.2
  · rw [childCode]
    exact entry.execute code codeLinked
  · rw [srcRegion, retRegion]
    intro a hit
    exact entry.reads _ (by simp) _ (hit.elim (srcSubset a) (retSubset a))
  · rw [outRegion]
    exact fun a hit => entry.writes _ (by simp [ownerWrites]) _ (outSubset a hit)
  · rw [childCode, outRegion]
    exact fun a here there => entry.immutable _ (by simp [codeLinked]) _ (by simp [ownerWrites]) a here (outSubset a there)
  · rw [srcRegion, outRegion]
    exact fun a here there => entry.separate _ (srcSubset a here) (outSubset a there)
  · rw [retRegion, outRegion]
    exact fun a here there => entry.separate _ (retSubset a here) (outSubset a there)
  · rw [childCode]
    exact separated
  · exact (entry.execute wrapper wrapperLinked _ atReturn).2
  · exact (entry.execute wrapper wrapperLinked _ atReturn).1

private def setSenderAddress : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩
private def setEventEndpoint : Instr := ⟨.lea .q .rsi {base := some .r12, disp := 16}, 5⟩

def endpointChild (owner s : Cpu) : Cpu :=
  enterCallState (step setEventEndpoint (step setSenderAddress s)) (endpointPC owner.rip) (owner.rip + 0xc8)

theorem endpoint_call {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner) (saved : SavedRegisters owner s)
    (pc : s.rip = (Site.wrapper ⟨44, by decide⟩).pc owner.rip)
    (eventPtr : s.regs.r12 = (event owner).base) :
    let child := endpointChild owner s
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧ trace.length ≤ 31 ∧
      Frame owner out ∧ SavedRegisters owner out ∧ out.ms = none ∧ out.regs.rsp = localBase owner ∧
      out.rip = owner.rip + 0xc8 ∧ out.regs.r12 = (event owner).base ∧ out.regs.r14 = s.regs.r14 ∧
      out.flags.df = s.flags.df ∧ Discv5.ShellEndpoint.X86_64.Result .windows child out ∧
      child.regs.rdi = localBase owner + 48 ∧ child.regs.rsi = (event owner).base + 16 ∧
      (∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a → child.mem.read a = s.mem.read a) ∧
      (∀ a, ¬(⟨(event owner).base + 16, 32⟩ : Region).Contains a →
        out.mem.read a = child.mem.read a) := by
  let a := step setSenderAddress s
  let b := step setEventEndpoint a
  let child := endpointChild owner s
  have aState : a = {s with regs := {s.regs with rdi := s.regs.rsp + 48}, rip := s.rip + 5} := by
    simp [a, setSenderAddress, step, live, Cpu.stopped, Cpu.setRip, Cpu.setReg, Ea.offset,
      Regs.get, Regs.set, Value.writeView]
  have aPC : a.rip = (Site.wrapper ⟨45, by decide⟩).pc owner.rip := by
    rw [aState, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have aLive : a.ms = none := by rw [aState]; exact live
  have aMem : a.mem = s.mem := by rw [aState]
  have aOutput : a.regs.r12 = (event owner).base := by rw [aState]; exact eventPtr
  have bState : b = {a with regs := {a.regs with rsi := a.regs.r12 + 16}, rip := a.rip + 5} := by
    simp [b, setEventEndpoint, step, aLive, Cpu.stopped, Cpu.setRip, Cpu.setReg, Ea.offset,
      Regs.get, Regs.set, Value.writeView]
  have bPC : b.rip = (Site.wrapper ⟨46, by decide⟩).pc owner.rip := by
    rw [bState, aPC]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState]; exact aMem
  have bSP : b.regs.rsp = localBase owner := by rw [bState, aState]; exact sp
  have target : b.rip + 5#64 + (-1160#64) = endpointPC owner.rip := by
    rw [bPC]
    simp only [Site.pc, BitVec.add_assoc, endpointPC, BitVec.sub_eq_add_neg]
    rfl
  have targetCanon : canonical (endpointPC owner.rip) = true := by
    let code : Region := ⟨endpointPC owner.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
    have linked : code ∈ linkedCode owner := by simp [code, linkedCode]
    have valid := entry.regionsValid code (by simp [linked])
    have start := offset_in valid (i := 0) (by change 0 < (Discv5.ShellEndpoint.X86_64.image .windows).length; decide)
    change code.Contains (endpointPC owner.rip + 0#64) at start
    exact (entry.execute code linked _ (by simpa only [BitVec.add_zero] using start)).2
  have ret : b.rip + 5#64 = owner.rip + 0xc8 := by
    rw [bPC]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have first := poll_branch_step entry stable ⟨44, by decide⟩ live pc setSenderAddress
    (by decide +kernel) rfl rfl none
  have second := poll_branch_step entry (frame_with_same_mem stable aMem) ⟨45, by decide⟩ aLive aPC
    setEventEndpoint (by decide +kernel) rfl rfl none
  obtain ⟨call, childLive, childPC, childSP, link, childFrame, keep⟩ :=
    relative_call_replay (pending := none) entry (frame_with_same_mem stable bMem) bLive bSP ⟨46, by decide⟩ bPC
      (endpointPC owner.rip) (-1160#64) (owner.rip + 0xc8) targetCanon (by decide +kernel) target ret
  have input : child.regs.rdi = localBase owner + 48 := by
    change b.regs.rdi = _
    rw [bState, aState]
    exact congrArg (· + 48) sp
  have output : child.regs.rsi = (event owner).base + 16 := by
    change b.regs.rsi = _
    rw [bState]
    exact congrArg (· + 16) aOutput
  have childOutput : child.regs.r12 = (event owner).base := by
    change b.regs.r12 = _
    rw [bState]
    exact aOutput
  have childSize : child.regs.r14 = s.regs.r14 := by
    change b.regs.r14 = _
    rw [bState, aState]
  have childDF : child.flags.df = s.flags.df := by
    change b.flags.df = _
    rw [bState, aState]
  have checked := endpoint_entry entry childFrame childLive childPC childSP input output link
  obtain ⟨out, trace, facts⟩ := Discv5.ShellEndpoint.X86_64.native_run checked
  have sourceLoan : Reads g owner child.regs.rdi 24 := by
    rw [input]
    exact local_read entry 48 24 (by decide)
  have targetLoan : Writes g owner child.regs.rsi 32 := by
    rw [output]
    have writable : event owner ∈ ownerWrites owner := by simp [ownerWrites]
    exact ⟨fun i hi => ⟨event owner, writable, event_contains entry 16 32 (by decide) hi⟩,
      fun i hi => entry.writes _ writable _ (event_contains entry 16 32 (by decide) hi)⟩
  have native : Replay g api owner socket child none (trace.map Trace.endpoint) [] out none := by
    simpa only [List.append_nil] using
      (Replay.endpoint childPC link childSP checked sourceLoan targetLoan facts.completed (.done out none))
  have returnedSP : out.regs.rsp = localBase owner := by
    rw [facts.abi.2.2.1, childSP, BitVec.sub_add_cancel]
  have unchanged (a : Val) (away : ¬(⟨(event owner).base + 16, 32⟩ : Region).Contains a) :
      out.mem.read a = child.mem.read a := by
    apply facts.frame a
    change ¬(⟨child.regs.rsi, 32⟩ : Region).Contains a
    rwa [output]
  have returnedFrame : Frame owner out := by
    intro p outside
    rw [unchanged p (fun hit => outside _ (by simp [ownerWrites]) ((output_region entry).2 _ hit))]
    exact childFrame p outside
  have kept (p : Val) (away : ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains p) :
      child.mem.read p = s.mem.read p :=
    (keep p away).trans (congrArg (fun m : Mem => m.read p) bMem)
  have returnedSaved : SavedRegisters owner out := by
    intro k fit
    apply Eq.trans _ (saved k fit)
    apply read_word_unchanged
    intro j inside
    rw [unchanged _ (fun hit =>
      entry.separate _ (spill_in_stack entry (by omega) (by omega) inside) ((output_region entry).2 _ hit))]
    exact kept _ (saved_byte_outside_call entry childSP fit inside)
  have traceBound := Discv5.ShellEndpoint.X86_64.trace_bound .windows child
  have observations : trace = Discv5.ShellEndpoint.X86_64.nativeTrace .windows child := facts.observations
  rw [← observations] at traceBound
  exact ⟨out, _, ((first.append second).append call).append native,
    by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega,
    returnedFrame, returnedSaved, facts.abi.1, returnedSP, facts.abi.2.1.trans link,
    (facts.abi.2.2.2 .r12 (by simp)).trans childOutput, (facts.abi.2.2.2 .r14 (by simp)).trans childSize,
    facts.effects.1.trans childDF, Discv5.ShellEndpoint.X86_64.reference_match facts, input,
    output, kept, unchanged⟩

end Discv5.ShellReceive.X86_64.Windows
