import Proofs.Discv5ShellSendX86_64WindowsEntry
import Equal.Discv5ShellSockaddrX86_64Windows

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (actionRegion)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 4000

theorem child_stack_geometry {api g table socket act s u}
    (entry : ScopedEntry api g table socket act s)
    (sp : u.regs.rsp = s.regs.rsp - 240)
    (dst : u.regs.rdx = sockaddrAddress s) :
    (Discv5.ShellSockaddr.X86_64.returnSlot u).Valid ∧
    (Discv5.ShellSockaddr.X86_64.outputRegion u).Valid ∧
    (∀ a, (Discv5.ShellSockaddr.X86_64.returnSlot u).Contains a → (frame s.regs.rsp).Contains a) ∧
    (∀ a, (Discv5.ShellSockaddr.X86_64.outputRegion u).Contains a → (frame s.regs.rsp).Contains a) ∧
    (Discv5.ShellSockaddr.X86_64.returnSlot u).Disjoint
      (Discv5.ShellSockaddr.X86_64.outputRegion u) := by
  have room := entry.stackRoom
  have max := s.regs.rsp.isLt
  have stackNat : (s.regs.rsp - 240#64).toNat = s.regs.rsp.toNat - 240 :=
    BitVec.toNat_sub_of_le room
  have addrNat : (s.regs.rsp - 184#64).toNat = s.regs.rsp.toNat - 184 :=
    BitVec.toNat_sub_of_le (by change 184 ≤ s.regs.rsp.toNat; omega)
  unfold Discv5.ShellSockaddr.X86_64.returnSlot Discv5.ShellSockaddr.X86_64.outputRegion
    Discv5.ShellSockaddr.X86_64.output
  have ptr : sockaddrAddress s = s.regs.rsp - 184 := by
    unfold sockaddrAddress localSP
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [sp, dst, ptr]
  change (s.regs.rsp - 240#64).toNat + 8 ≤ 2^64 ∧ (s.regs.rsp - 184#64).toNat + 32 ≤ 2^64 ∧
    (∀ a : Val, (s.regs.rsp - 240#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 240#64).toNat + 8 →
      (s.regs.rsp - 240#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 240#64).toNat + 240) ∧
    (∀ a : Val, (s.regs.rsp - 184#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 184#64).toNat + 32 →
      (s.regs.rsp - 240#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 240#64).toNat + 240) ∧
    (∀ a : Val, (s.regs.rsp - 240#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 240#64).toNat + 8 →
      ¬ ((s.regs.rsp - 184#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 184#64).toNat + 32))
  rw [stackNat, addrNat]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  all_goals intro a bounds; omega

theorem child_input_geometry {api g table socket endpoint payload s u}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (src : u.regs.rdi = s.regs.rsi + 16) :
    (Discv5.ShellSockaddr.X86_64.inputRegion u).Valid ∧
    ∀ a, (Discv5.ShellSockaddr.X86_64.inputRegion u).Contains a →
      (actionRegion s (.send endpoint payload)).Contains a := by
  have actionValid := entry.dataValid (actionRegion s (.send endpoint payload)) (by simp [inputRegions])
  have start : (s.regs.rsi + 16#64).toNat = s.regs.rsi.toNat + 16 := by
    change s.regs.rsi.toNat + (56 + payload.length) ≤ 2^64 at actionValid
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold Discv5.ShellSockaddr.X86_64.inputRegion Discv5.ShellSockaddr.X86_64.input
  rw [src]
  change (s.regs.rsi + 16#64).toNat + 32 ≤ 2^64 ∧
    ∀ a : Val, (s.regs.rsi + 16#64).toNat ≤ a.toNat ∧
      a.toNat < (s.regs.rsi + 16#64).toNat + 32 →
    s.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsi.toNat + (56 + payload.length)
  change s.regs.rsi.toNat + (56 + payload.length) ≤ 2^64 at actionValid
  rw [start]
  constructor
  · omega
  · intro a bounds
    omega

theorem child_image {api g table socket act s u}
    (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s u) (pc : u.rip = childPC s.rip) :
    Discv5.ShellSockaddr.X86_64.ImageLoaded .windows u.rip u.mem := by
  have childIn : childCode s.rip ∈ textRegions s.rip := by simp [textRegions]
  have valid := entry.textValid _ childIn
  unfold Discv5.ShellSockaddr.X86_64.ImageLoaded Discv5.ShellSockaddr.X86_64.memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ fit
    change i < Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length at fit
    simp only [List.getElem_map, List.getElem_range, pc]
    have byte : (childCode s.rip).Contains (childPC s.rip + BitVec.ofNat 64 i) :=
      region_offset _ valid i fit
    rw [stable _ (entry.stable _ (List.mem_append_left _ childIn) _ byte),
      entry.childLoaded i fit, getElem!_pos Discv5.ShellSockaddr.X86_64.Profile.windowsImage i fit]
    rfl

theorem sockaddr_checks {api g table socket endpoint payload s u}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (stable : Frame api s u) (pc : u.rip = childPC s.rip) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 240)
    (src : u.regs.rdi = s.regs.rsi + 16)
    (dst : u.regs.rdx = sockaddrAddress s)
    (ret : Discv5.ShellSockaddr.X86_64.continuation u = s.rip + 83)
    (typed : Discv5.ShellSockaddr.X86_64.Encoded u endpoint) :
    Discv5.ShellSockaddr.X86_64.Entry .windows g u := by
  obtain ⟨returnValid, outValid, retIn, outIn, retApart⟩ := child_stack_geometry entry sp dst
  obtain ⟨inValid, inputIn⟩ := child_input_geometry entry src
  have childIn : childCode s.rip ∈ textRegions s.rip := by simp [textRegions]
  have childValid := entry.textValid _ childIn
  have aligned := entry.stackAligned
  have stackNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 240 := by
    rw [sp, BitVec.toNat_sub_of_le entry.stackRoom]
    rfl
  let returnSite : Site := .wrapper ⟨20, by decide⟩
  have returnInside : (wrapperCode s.rip).Contains (s.rip + 83) := by
    have byte := entry.site_byte returnSite 0 returnSite.positive
    change (wrapperCode s.rip).Contains (s.rip + 83#64 + 0#64) at byte
    simpa only [BitVec.add_zero] using byte
  have apart : (wrapperCode s.rip).Disjoint (childCode s.rip) := by
    have pairwise := entry.codePairwise
    unfold textRegions at pairwise
    exact (List.pairwise_cons.mp pairwise).1 _ (by simp)
  have frameRead : frame s.regs.rsp ∈ inputRegions s (.send endpoint payload) ++
      [frame s.regs.rsp] := by simp
  have childShape : Discv5.ShellSockaddr.X86_64.code .windows u = childCode s.rip := by
    simp only [Discv5.ShellSockaddr.X86_64.code, childCode, pc]
    rfl
  refine ⟨child_image entry stable pc, live, childShape ▸ childValid, inValid, outValid, returnValid,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, retApart, ?_, ?_, ?_, ?_⟩
  · rw [stackNat]
    have := entry.stackRoom
    omega
  · have valid := entry.dataValid (frame s.regs.rsp) (by simp [writableRegions])
    have inside := region_offset _ valid 8 (by change 8 < 240; decide)
    have grant := (entry.readGrant _ frameRead _ inside).2
    simpa only [sp] using grant
  · intro a linked
    exact entry.codeGrant _ childIn _ (childShape ▸ linked)
  · rintro a (input | returnWord)
    · exact entry.readGrant _ (by simp [inputRegions]) _ (inputIn _ input)
    · exact entry.readGrant _ frameRead _ (retIn _ returnWord)
  · intro a inOut
    exact entry.writeGrant _ (.inl (outIn _ inOut))
  · intro a linked inOut
    exact entry.writesSeparate _ (by simp [writableRegions]) _
      (List.mem_append_left _ childIn) _ (outIn _ inOut) (childShape ▸ linked)
  · intro a input inOut
    exact entry.writesSeparate _ (by simp [writableRegions]) _ (by simp [inputRegions])
      _ (outIn _ inOut) (inputIn _ input)
  · rw [ret, childShape]
    exact apart _ returnInside
  · rw [ret]
    exact (entry.codeGrant _ (by simp [textRegions]) _ returnInside).2
  · rw [ret]
    exact (entry.codeGrant _ (by simp [textRegions]) _ returnInside).1
  · cases endpoint
    · exact .inl typed.2.1
    · exact .inr typed.2.1

theorem checked_child {api g table socket endpoint payload s u}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (stable : Frame api s u) (pc : u.rip = childPC s.rip) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 240)
    (src : u.regs.rdi = s.regs.rsi + 16)
    (dst : u.regs.rdx = sockaddrAddress s)
    (ret : Discv5.ShellSockaddr.X86_64.continuation u = s.rip + 83)
    (typed : Discv5.ShellSockaddr.X86_64.Encoded u endpoint) :
    ∃ (t : Cpu) (trace : List Access),
      Edge api g table socket s.rip (continuation s) .idle u (trace.map Observation.child) [] .idle t ∧
      trace.length ≤ 26 ∧ Discv5.ShellSockaddr.X86_64.Result .windows u t endpoint ∧
      Discv5.ShellSockaddr.X86_64.Preserved u t ∧
      (∀ event ∈ trace, Discv5.ShellSockaddr.X86_64.EventGranted .windows g u event) ∧ Frame api s t ∧
      (∀ a, ¬(Discv5.ShellSockaddr.X86_64.outputRegion u).Contains a → t.mem.read a = u.mem.read a) ∧
      trace = Discv5.ShellSockaddr.X86_64.nativeTrace .windows u := by
  have checked := X86_64.Windows.discv5_shell_sockaddr.equal
  have child := sockaddr_checks entry stable pc live sp src dst ret typed
  obtain ⟨t, trace, complete, cost, _⟩ := checked.termination g u child
  have result := checked.reference g u t trace endpoint child typed complete
  have abi := checked.abi g u t trace child complete
  have safety := checked.memorySafety g u t trace child complete
  have childIn : childCode s.rip ∈ textRegions s.rip := by simp [textRegions]
  have away : u.rip ≠ continuation s := by
    intro same
    have outside := (entry.outsideReturns (continuation s) (by simp)).2.2 _ childIn
    apply outside
    have byte : (childCode s.rip).Contains (childPC s.rip + 0#64) :=
      region_offset _ (entry.textValid _ childIn) 0 (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length; decide)
    simpa only [← same, pc, BitVec.add_zero] using byte
  have completed : Discv5.ShellSockaddr.X86_64.Completed .windows (childPC s.rip) (s.rip + 83) u trace t :=
    pc ▸ ret ▸ complete
  refine ⟨t, trace, .child away pc completed, cost, result, abi, safety.1, ?_, safety.2, (Discv5.ShellSockaddr.X86_64.complete child complete).traceEq⟩
  intro a out
  obtain ⟨_, _, _, outIn, _⟩ := child_stack_geometry entry sp dst
  have unchanged : ¬ (Discv5.ShellSockaddr.X86_64.outputRegion u).Contains a :=
    fun h => out (.inl (outIn _ h))
  exact (safety.2 _ unchanged).trans (stable _ out)

end Discv5.ShellSend.X86_64.Windows
