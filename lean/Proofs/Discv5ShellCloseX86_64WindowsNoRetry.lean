import Proofs.Discv5ShellCloseX86_64WindowsSelect
import Proofs.Discv5ShellCloseX86_64WindowsEpilogue

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context)
open Discv5.ShellClose.X86_64.MacOS (Writes popState)
open Discv5.ShellClose.X86_64.Linux (zeroStatus)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills)
open Discv5.ShellClose.X86_64.MacOS (popInstruction)

set_option maxRecDepth 5500
set_option maxHeartbeats 800000

structure Returned (s v : Cpu) (c : Context) : Prop where
  pc : v.rip = continuation s
  sp : v.regs.rsp = s.regs.rsp + 8
  live : v.ms = none
  status : v.regs.rax = 0
  output : contextEncoded (context s).base v c
  preserved : ∀ k < 6, v.regs.get (spillRegister k) = s.regs.get (spillRegister k)
  ambient : Ambient s v
  writes : Writes (allowedWrites s) s.mem v.mem

def publicPops (base sp : Val) : Nat → List Observation
  | 0 => []
  | n+1 => publicPops base sp n ++
      [⟨base + BitVec.ofNat 64 offsets[29+n]!, (popInstruction n).len,
        some (sp - BitVec.ofNat 64 (8 * (6-n)), 8), none, [], none⟩]

def publicExit (base sp : Val) : List Observation :=
  [atSite base (wrap 27), atSite base (wrap 28)] ++ publicPops base sp 6 ++
    [atSite base (wrap 35) (some (sp, 8))]

private theorem popPublic (s v : Cpu) (pc : v.rip = (wrap 29).pc s.rip)
    (sp : v.regs.rsp = spillAddress s 6) (live : v.ms = none) (n : Nat) (fit : n ≤ 6) :
    popTrace v n = publicPops s.rip s.regs.rsp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := pop_properties s v pc sp live n (by omega)
    have edge : observe (popState v n) (popInstruction n) =
        ⟨s.rip + BitVec.ofNat 64 offsets[29+n]!, (popInstruction n).len,
           some (s.regs.rsp - BitVec.ofNat 64 (8 * (6-n)), 8), none, [], none⟩ := by
      have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;>
        change (⟨(popState v _).rip, _, some ((popState v _).regs.rsp, 8), none, [], none⟩ : Observation) = _ <;>
        rw [old.2.2.1, old.2.2.2] <;> rfl
    change popTrace v n ++ [_] = publicPops s.rip s.regs.rsp n ++ [_]
    rw [ih (by omega), edge]

theorem tailPublic {s u : Cpu} (live : u.ms = none) (pc : u.rip = (wrap 27).pc s.rip)
    (sp : u.regs.rsp = spillAddress s 11) :
    tailTrace u = publicExit s.rip s.regs.rsp := by
  let z := zeroStatus u
  let v := undoAlign z
  have zPC : z.rip = (wrap 28).pc s.rip := by
    change u.rip + 2#64 = _
    rw [pc]
    exact advanceSite s.rip (wrap 27) (wrap 28) 2 rfl
  have vPC : v.rip = (wrap 29).pc s.rip := by
    change u.rip + 2#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]
    exact advanceSite s.rip (wrap 27) (wrap 29) 6 rfl
  have vSP : v.regs.rsp = spillAddress s 6 := by
    change u.regs.rsp + 40#64 = _
    rw [sp]
    unfold spillAddress
    bv_omega
  have props := pop_properties s v vPC vSP live 6 (by decide)
  have ret : observe (popState v 6) (wrap 35).instruction = atSite s.rip (wrap 35) (some (s.regs.rsp, 8)) := by
    change (⟨(popState v 6).rip, 1, some ((popState v 6).regs.rsp, 8), none, [], none⟩ : Observation) = _
    rw [props.2.2.2, props.2.2.1]
    simp [spillAddress]
    rfl
  have first : observe u (wrap 27).instruction = atSite s.rip (wrap 27) := by
    change (⟨u.rip, 2, none, none, [], none⟩ : Observation) = _
    rw [pc]
    rfl
  have second : observe z (wrap 28).instruction = atSite s.rip (wrap 28) := by
    change (⟨z.rip, 4, none, none, [], none⟩ : Observation) = _
    rw [zPC]
    rfl
  change [observe u (wrap 27).instruction, observe z (wrap 28).instruction] ++
    popTrace v 6 ++ [observe (popState v 6) (wrap 35).instruction] = _
  rw [first, second, ret, popPublic s v vPC vSP live 6 (by decide)]
  rfl

theorem tailReturns {g : Grants} {targets : ImportTargets} {c out : Context} {replies : Replies} {s u : Cpu}
    (entry : Entry g targets c s) (live : u.ms = none)
    (written : Writes (allowedWrites s) s.mem u.mem)
    (pc : u.rip = (wrap 27).pc s.rip) (sp : u.regs.rsp = spillAddress s 11)
    (encoded : contextEncoded (context s).base u out) (saved : SavedSpills s u) :
    CertifiedReplay s targets replies u (tailTrace u) [] (finalReturn s u) ∧ Returned s (finalReturn s u) out := by
  let z := zeroStatus u
  let v := undoAlign z
  have vpc : v.rip = (wrap 29).pc s.rip := by
    change u.rip + 2#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]
    exact advanceSite s.rip (wrap 27) (wrap 29) 6 rfl
  have vsp : v.regs.rsp = spillAddress s 6 := by
    change u.regs.rsp + 40#64 = _
    rw [sp]
    unfold spillAddress
    bv_omega
  have props := pop_properties s v vpc vsp live 6 (by decide)
  have status := pops_rax s v vpc vsp live 6 (by decide)
  have mem : (popState v 6).mem = u.mem := props.2.1
  refine ⟨executeTail entry live written pc sp, rfl, rfl, props.1, ?_, ?_, ?_, ?_, ?_⟩
  · change (popState v 6).regs.rax = _
    exact status
  · change (popState v 6).mem.readSize .q (context s).base = out.slot ∧
      (popState v 6).mem.readSize .q ((context s).base + 16) = out.life.encoding
    rw [mem]
    exact encoded
  · intro k fit
    have same : (finalReturn s u).regs.get (spillRegister k) = (popState v 6).regs.get (spillRegister k) := by
      have indices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [same, pops_register s v vpc vsp live 6 k (by decide) fit, if_pos (by omega)]
    exact saved.words k fit
  · change Ambient s (popState v 6)
    exact saved.ambient.trans (popsAmbient s v vpc vsp live 6 (by decide))
  · change Writes (allowedWrites s) s.mem (popState v 6).mem
    rw [mem]
    exact written

theorem noRetry {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies} {s : Cpu}
    (entry : Entry g targets c s) (unresolved : c.life = .socketUnknown ∨ c.life = .startupUnknown) :
    ∃ trace final, CertifiedReplay s targets replies s trace [] final ∧ Returned s final c ∧ trace.length ≤ 19 ∧
      trace = publicEntry s.rip s.regs.rsp (context s).base ++ publicExit s.rip s.regs.rsp := by
  obtain ⟨_, front, length, publicFront⟩ := selectLifecycle (replies := replies) entry
  let u := afterLifecycle s c.life
  have pc : u.rip = (wrap 27).pc s.rip := by
    change (lifecycleSite c.life).pc s.rip = _
    rcases unresolved with h | h <;> rw [h] <;> rfl
  have encoded : contextEncoded (context s).base u c := by
    change (spills s 6).readSize .q (context s).base = c.slot ∧
      (spills s 6).readSize .q ((context s).base + 16) = c.life.encoding
    have first : (spills s 6).readSize .q (context s).base = s.mem.readSize .q (context s).base := by
      simpa only [BitVec.add_zero] using frameContextWord entry 0 (by decide)
    exact ⟨first.trans entry.contextValue.1, (frameContextWord entry 16 (by decide)).trans entry.contextValue.2⟩
  have tail := tailReturns (replies := replies) (u := u) entry entry.live (spillsWrites entry 6 (by decide)) pc rfl encoded ⟨(fun k fit => savedSpill entry 6 (by decide) fit), rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, front.append tail.1, tail.2, by rw [List.length_append, length]; change 10 + 9 ≤ 19; decide, by rw [publicFront, tailPublic (s := s) (u := u) entry.live pc rfl]⟩

end Discv5.ShellClose.X86_64.Windows
