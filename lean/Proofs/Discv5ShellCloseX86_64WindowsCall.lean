import Proofs.Discv5ShellCloseX86_64WindowsSelect
import Proofs.Discv5ShellCloseX86_64MacOSCall

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Request Completion)
open Discv5.ShellClose.X86_64.MacOS (Writes ripJump_effect)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less call_effect read_write_word read_word_unchanged)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 900000

inductive NativeImport
  | socket
  | startup

def NativeImport.site : NativeImport → Site
  | .socket => wrap 13
  | .startup => wrap 19

def NativeImport.resume : NativeImport → Site
  | .socket => wrap 14
  | .startup => wrap 20

def NativeImport.thunk : NativeImport → Site
  | .socket => .thunkClose
  | .startup => .thunkCleanup

def NativeImport.displacement : NativeImport → Val
  | .socket => 0x148a
  | .startup => 0x1422

def NativeImport.target (targets : ImportTargets) : NativeImport → Val
  | .socket => targets.close
  | .startup => targets.cleanup

def NativeImport.reply (replies : Replies) : NativeImport → ReturnState
  | .socket => replies.close
  | .startup => replies.cleanup

def NativeImport.request (u : Cpu) : NativeImport → Request
  | .socket => .closeSocket u.regs.rcx
  | .startup => .cleanup

def NativeImport.slot (name : NativeImport) (base : Val) : Region :=
  ⟨name.thunk.pc base + 6 + name.displacement, 8⟩

theorem slotRegion (s : Cpu) (name : NativeImport) :
    name.slot s.rip ∈ importRegions s := by
  cases name
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem slotValue {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (name : NativeImport) :
    s.mem.readSize .q (name.slot s.rip).base = name.target targets := by
  cases name
  · exact entry.closeValue
  · exact entry.cleanupValue

private theorem slotStable {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu} {m : Mem}
    (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem m) (name : NativeImport) :
    m.readSize .q (name.slot s.rip).base = name.target targets := by
  apply Eq.trans (b := s.mem.readSize .q (name.slot s.rip).base)
  · apply read_word_unchanged
    intro i bound
    have part := List.mem_append_right (codeRegions s) (slotRegion s name)
    exact keepByte entry writes _ (List.mem_append_left _ part) _
      (region_offset _ (entry.valid _ (List.mem_append_left _ part)) _ bound)
  · exact slotValue entry name

theorem homeWritesFrame (reply : ReturnState) (sp a : Val) (m : Mem)
    (outside : ∀ j : Fin 32, a ≠ sp + 8 + BitVec.ofNat 64 j.val) :
    (reply.writeHome sp m).read a = m.read a := by
  unfold ReturnState.writeHome
  induction reply.homeWrites generalizing m with
  | nil => rfl
  | cons cell cells ih =>
    obtain ⟨i, byte⟩ := cell
    rw [List.foldl_cons, ih, Mem.read_write_ne _ _ _ _ (outside i)]

def atThunk (name : NativeImport) (base : Val) (u : Cpu) : Cpu :=
  (u.push .q (name.resume.pc base)).setRip (name.thunk.pc base)

def atAPI (name : NativeImport) (targets : ImportTargets) (base : Val) (u : Cpu) : Cpu :=
  (atThunk name base u).setRip (name.target targets)

def afterCall (name : NativeImport) (targets : ImportTargets) (replies : Replies) (base : Val) (u : Cpu) : Cpu :=
  (name.reply replies).finish (atAPI name targets base u)

theorem thunkSP {s u : Cpu} (sp : u.regs.rsp = spillAddress s 11) (base : Val) (name : NativeImport) :
    (atThunk name base u).regs.rsp = spillAddress s 12 := by
  change u.regs.rsp - 8#64 = _
  rw [sp, spill_one_less]

theorem returnedSP {s u : Cpu} (sp : u.regs.rsp = spillAddress s 11)
    (base : Val) (name : NativeImport) (targets : ImportTargets) (replies : Replies) :
    (afterCall name targets replies base u).regs.rsp = spillAddress s 11 := by
  change u.regs.rsp - 8#64 + 8#64 = _
  rw [BitVec.sub_add_cancel, sp]

theorem returnedPC (base : Val) (name : NativeImport) (targets : ImportTargets) (replies : Replies) (u : Cpu) :
    (afterCall name targets replies base u).rip = name.resume.pc base := by
  change (u.mem.writeSize .q (u.regs.rsp - 8#64) (name.resume.pc base)).readSize .q (u.regs.rsp - 8#64) = _
  exact read_write_word _ _ _

theorem homeWithin {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (j : Fin 32) :
    (frame s).Contains (spillAddress s 12 + 8 + BitVec.ofNat 64 j.val) := by
  have valid := entry.valid (frame s) (by simp)
  have fit : 8 + j.val < (frame s).size := by
    change 8 + j.val < 96
    have := j.isLt
    omega
  have e : spillAddress s 12 + 8 + BitVec.ofNat 64 j.val =
      (frame s).base + BitVec.ofNat 64 (8 + j.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [e]
  exact region_offset _ valid _ fit

theorem returnedWrites {g : Grants} {targets : ImportTargets} {c : Context} {s u : Cpu}
    (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (sp : u.regs.rsp = spillAddress s 11) (name : NativeImport) (replies : Replies) :
    Writes (allowedWrites s) s.mem (afterCall name targets replies s.rip u).mem := by
  have rsp := thunkSP sp s.rip name
  have stacked : (atThunk name s.rip u).mem =
      u.mem.writeSize .q (spillAddress s 12) (name.resume.pc s.rip) := by
    change u.mem.writeSize .q (u.regs.rsp - 8#64) _ = _
    rw [sp, spill_one_less]
  have before : Writes (allowedWrites s) s.mem (atThunk name s.rip u).mem := by
    rw [stacked]
    exact writes.trans (stackWrites entry _ 12 _ (by decide) (by decide))
  intro addr outside
  change ((name.reply replies).writeHome (atThunk name s.rip u).regs.rsp
    (atThunk name s.rip u).mem).read addr = _
  rw [rsp, homeWritesFrame]
  · exact before _ outside
  · intro j eq
    exact outside (frame s) (by simp [allowedWrites]) (eq.symm ▸ homeWithin entry j)

theorem callLeavesContext {g : Grants} {targets : ImportTargets} {c recorded : Context} {s u : Cpu}
    (entry : Entry g targets c s) (sp : u.regs.rsp = spillAddress s 11)
    (encoded : contextEncoded (context s).base u recorded) (name : NativeImport) (replies : Replies) :
    contextEncoded (context s).base (afterCall name targets replies s.rip u) recorded := by
  let v := afterCall name targets replies s.rip u
  have word (off : Nat) (fits : off + 8 ≤ 64) :
      v.mem.readSize .q ((context s).base + BitVec.ofNat 64 off) =
        u.mem.readSize .q ((context s).base + BitVec.ofNat 64 off) := by
    apply read_word_unchanged
    intro i bound
    let addr := (context s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    have part : (context s).Contains addr := by
      unfold addr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact region_offset _ (entry.valid (context s) (by simp)) _
        (by change off + i < 64; omega)
    have apart : ¬(frame s).Contains addr := fun hit => entry.frameContextApart _ hit part
    have stackAddr : u.regs.rsp - 8#64 = spillAddress s 12 := by rw [sp, spill_one_less]
    change ((name.reply replies).writeHome (u.regs.rsp - 8#64)
      (u.mem.writeSize .q (u.regs.rsp - 8#64) (name.resume.pc s.rip))).read addr = _
    rw [stackAddr, homeWritesFrame]
    · apply Discv5.Bucket.X86_64.writeN_outside
      intro j valid same
      exact apart (same ▸ slotInside entry (by decide : 0 < 12) (by decide : 12 ≤ 12) valid)
    · intro j same
      exact apart (same.symm ▸ homeWithin entry j)
  refine ⟨?_, (word 16 (by decide)).trans encoded.2⟩
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  exact first.trans encoded.1

theorem callLeavesSavedSpills {g : Grants} {targets : ImportTargets} {c : Context}
    {s u : Cpu} (entry : Entry g targets c s) (sp : u.regs.rsp = spillAddress s 11)
    (saved : SavedSpills s u) (name : NativeImport) (replies : Replies) :
    SavedSpills s (afterCall name targets replies s.rip u) := by
  have ambient : Ambient u (afterCall name targets replies s.rip u) := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    change (((u.mxcsr &&& 0xffffffc0#32) ||| ((name.reply replies).mxcsr &&& 0x3f#32)) &&& 0xffffffc0#32) = _
    simp [BitVec.and_or_distrib_right, BitVec.and_assoc]
  refine ⟨?_, saved.ambient.trans ambient⟩
  intro k kFit
  rw [← saved.words k kFit]
  apply read_word_unchanged
  intro i iFit
  let addr := spillAddress s (k+1) + BitVec.ofNat 64 i
  have stackAddr : u.regs.rsp - 8#64 = spillAddress s 12 := by rw [sp, spill_one_less]
  change ((name.reply replies).writeHome (u.regs.rsp - 8#64)
    (u.mem.writeSize .q (u.regs.rsp - 8#64) (name.resume.pc s.rip))).read addr = _
  rw [stackAddr, homeWritesFrame]
  · apply Discv5.Bucket.X86_64.writeN_outside
    intro j jFit
    exact stackWordApart entry (by omega) (by decide) (by omega) (by decide) (by omega) iFit jFit
  · intro j same
    unfold addr at same
    change spillAddress s (k+1) + BitVec.ofNat 64 i = spillAddress s 12 + 8 + BitVec.ofNat 64 j.val at same
    have values := congrArg BitVec.toNat same
    have lo := entry.enoughStack
    have hi := s.regs.rsp.isLt
    have jFit := j.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at values
    rw [slotNat entry (k+1) (by omega), slotNat entry 12 (by decide)] at values
    have normalized : (s.regs.rsp.toNat - 8 * (k+1) + i % 2^64) % 2^64 =
        ((s.regs.rsp.toNat - 8*12 + 8) % 2^64 + j.val % 2^64) % 2^64 := values
    clear values
    omega

def callTrace (name : NativeImport) (targets : ImportTargets) (replies : Replies) (base : Val) (u : Cpu) :
    List Observation :=
  [observe u name.site.instruction,
   observe (atThunk name base u) name.thunk.instruction,
   observeAPI (name.reply replies) (atAPI name targets base u) (name.request u)]

def publicCall (base sp : Val) (targets : ImportTargets) (name : NativeImport)
    (homeOffsets : List (Fin 32)) (request : Request) : List Observation :=
  let callSP := sp - 96
  [atSite base name.site none (some (callSP, 8)),
   atSite base name.thunk (some ((name.slot base).base, 8)),
   ⟨name.target targets, 0, some (callSP, 8), none,
     homeOffsets.map (fun i => callSP + 8 + BitVec.ofNat 64 i.val), some request⟩]

theorem callPublic {s u : Cpu} {name : NativeImport} {targets : ImportTargets} {replies : Replies}
    (pc : u.rip = name.site.pc s.rip) (sp : u.regs.rsp = spillAddress s 11)
    (request : Request) (arg : name.request u = request) :
    callTrace name targets replies s.rip u =
      publicCall s.rip s.regs.rsp targets name ((name.reply replies).homeWrites.map Prod.fst) request := by
  have stack : u.regs.rsp - 8#64 = s.regs.rsp - 96#64 := by
    rw [sp, spill_one_less]
    rfl
  have call : observe u name.site.instruction =
      atSite s.rip name.site none (some (s.regs.rsp - 96#64, 8)) := by
    cases name <;>
      change (⟨u.rip, 5, none, some (u.regs.rsp - 8#64, 8), [], none⟩ : Observation) = _ <;>
      rw [pc, stack] <;> rfl
  have thunk : observe (atThunk name s.rip u) name.thunk.instruction =
      atSite s.rip name.thunk (some ((name.slot s.rip).base, 8)) := by
    cases name <;> rfl
  unfold callTrace publicCall
  rw [call, thunk, arg]
  change ([_, _, ⟨name.target targets, 0, some (u.regs.rsp - 8#64, 8), none,
    (name.reply replies).homeWrites.map _, some request⟩] : List Observation) = _
  have apiSP : (atAPI name targets s.rip u).regs.rsp = s.regs.rsp - 96#64 := stack
  dsimp only
  rw [stack, apiSP, List.map_map]
  rfl

theorem executeCall {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s u : Cpu} (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (name : NativeImport) (live : u.ms = none) (pc : u.rip = name.site.pc s.rip)
    (sp : u.regs.rsp = spillAddress s 11) :
    CertifiedReplay s targets replies u (callTrace name targets replies s.rip u)
      [(name.request u, (name.reply replies).completion)] (afterCall name targets replies s.rip u) := by
  have next : u.rip + 5#64 = name.resume.pc s.rip := by
    rw [pc]
    exact advanceSite s.rip name.site name.resume 5 (by cases name <;> rfl)
  have call : step name.site.instruction u = atThunk name s.rip u := by
    cases name
    · have dest : u.rip + 5#64 + 0xb8a = Site.thunkClose.pc s.rip := by
        rw [next]
        exact advanceSite s.rip (wrap 14) .thunkClose 0xb8a rfl
      have exec : canonical (u.rip + 5#64 + 0xb8a) = true := dest ▸ siteCanonical entry .thunkClose
      change step ⟨.call (.rel 0xb8a), 5⟩ u = _
      rw [call_effect _ _ live exec, dest, next]
      rfl
    · have dest : u.rip + 5#64 + 0xbb3 = Site.thunkCleanup.pc s.rip := by
        rw [next]
        exact advanceSite s.rip (wrap 20) .thunkCleanup 0xbb3 rfl
      have exec : canonical (u.rip + 5#64 + 0xbb3) = true := dest ▸ siteCanonical entry .thunkCleanup
      change step ⟨.call (.rel 0xbb3), 5⟩ u = _
      rw [call_effect _ _ live exec, dest, next]
      rfl
  let v := atThunk name s.rip u
  have stackAddr : u.regs.rsp - 8#64 = spillAddress s 12 := by rw [sp, spill_one_less]
  have stackedWrites : Writes (allowedWrites s) s.mem v.mem := by
    change Writes _ s.mem (u.mem.writeSize .q (u.regs.rsp - 8#64) (name.resume.pc s.rip))
    rw [stackAddr]
    exact writes.trans (stackWrites entry _ 12 _ (by decide) (by decide))
  have first := executeSite (replies := replies) entry writes name.site pc live call
  have content : v.mem.readSize .q (v.rip + 6 + name.displacement) = name.target targets := slotStable entry stackedWrites name
  have targetEx : canonical (name.target targets) = true := by
    cases name
    · simpa only [BitVec.add_zero] using (entry.targetsExecutable.1 0 (by decide)).2
    · simpa only [BitVec.add_zero] using (entry.targetsExecutable.2.1 0 (by decide)).2
  have opcode : name.thunk.instruction = Discv5.ShellClose.X86_64.MacOS.ripJump name.displacement := by
    cases name <;> rfl
  have jump : step name.thunk.instruction v = atAPI name targets s.rip u := by
    rw [opcode]
    exact ripJump_effect v name.displacement _ live content targetEx
  have second := executeSite (replies := replies) entry stackedWrites name.thunk rfl live jump
  have third : CertifiedReplay s targets replies (atAPI name targets s.rip u)
      [observeAPI (name.reply replies) (atAPI name targets s.rip u) (name.request u)]
      [(name.request u, (name.reply replies).completion)] (afterCall name targets replies s.rip u) := by
    cases name
    · exact .close live rfl (.nil _)
    · exact .cleanup live rfl (.nil _)
  exact first.append (second.append third)

end Discv5.ShellClose.X86_64.Windows
