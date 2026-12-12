import Proofs.Discv5ShellCloseARM64WindowsSelect
import Proofs.Discv5ShellCloseARM64WindowsRestore
import Proofs.Discv5ShellCloseARM64WindowsCall

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Lifecycle Request)
open Discv5.ShellNow.ARM64.System (sitePC site_succ popPair popFinal)

def atSite (base : Address) (index : Nat) (reads writes : Option (Address × Nat) := none) : Observation :=
  ⟨sitePC base index, reads, writes, none⟩

def entryTrace (base sp ptr : Address) : List Observation :=
  [atSite base 0 none (some (sp - 64, 16)), atSite base 1,
   atSite base 2 none (some (sp - 64 + 16, 16)), atSite base 3 none (some (sp - 64 + 32, 16)),
   atSite base 4 none (some (sp - 64 + 48, 16)), atSite base 5, atSite base 6 (some (ptr + 16, 8)),
   atSite base 7, atSite base 8]

def publicHandle (base ptr : Address) : List Observation :=
  [atSite base 9 (some (ptr, 8)), atSite base 10, atSite base 11]

def publicExit (base sp : Address) : List Observation :=
  [atSite base 27, atSite base 28 (some (sp - 64 + 48, 16)), atSite base 29 (some (sp - 64 + 32, 16)),
   atSite base 30 (some (sp - 64 + 16, 16)), atSite base 31 (some (sp - 64, 16)), atSite base 32]

def publicRelease (base ptr : Address) : List Observation :=
  [atSite base 20 none (some (ptr + 16, 8)), atSite base 21]

def publicSocketUnknown (base ptr : Address) : List Observation :=
  [atSite base 22, atSite base 23 none (some (ptr + 16, 8)), atSite base 24]

def publicStartupUnknown (base ptr : Address) : List Observation :=
  [atSite base 25, atSite base 26 none (some (ptr + 16, 8))]

def publicCall (base : Address) (targets : ImportTargets) (name : NativeImport)
    (request : Request) : List Observation :=
  [atSite base (callIndex name).val] ++ thunkTrace base name ++
    [⟨name.target targets, none, none, some request⟩]

theorem callPublic {base : Address} {targets : ImportTargets} {name : NativeImport} {u : State}
    (pc : u.pc = callSite base name) (request : Request) (arg : issued name u = request) :
    callTrace base name targets u = publicCall base targets name request := by
  have plain : observe u instructions[(callIndex name).val]! = ⟨u.pc, none, none, none⟩ := by
    cases name <;> rfl
  unfold callTrace publicCall
  rw [plain, pc, arg]
  rfl

theorem entryPublic (s : State) (life : Lifecycle) :
    prologueTrace s ++ lifecycleTrace s life = entryTrace s.pc s.sp (context s).base := by
  have pc0 : sitePC s.pc 0 = s.pc := by simp [sitePC]
  have bottom : s.sp + (-64#64) = s.sp - 64 := (BitVec.sub_eq_add_neg _ _).symm
  unfold prologueTrace lifecycleTrace entryTrace atSite
  change (([⟨s.pc, none, some (s.sp + (-64#64), 16), none⟩, _, _, _, _] : List Observation) ++ [_, _, _, _]) = _
  rw [pc0, bottom]
  rfl

theorem handlePublic (s : State) (c : Context) (active : lifeSite c.life = 9) :
    handleTrace s c = publicHandle s.pc (context s).base := by
  unfold handleTrace publicHandle atSite
  change ([⟨sitePC s.pc (lifeSite c.life), some ((context s).base + 0#64, 8), none, none⟩, _, _] : List Observation) = _
  rw [active, BitVec.add_zero]
  rfl

theorem restorePublic {s u : State} (stack : u.sp = saveBase s) (pc : u.pc = sitePC s.pc 28) :
    restoreTrace s u = (publicExit s.pc s.sp).drop 1 := by
  unfold restoreTrace publicExit atSite
  have p1 : (popPair s u 3).pc = sitePC s.pc 29 := by change u.pc + 4#64 = _; rw [pc, site_succ]
  have p2 : (popPair s (popPair s u 3) 2).pc = sitePC s.pc 30 := by
    change (popPair s u 3).pc + 4#64 = _
    rw [p1, site_succ]
  have p3 : (popThree s u).pc = sitePC s.pc 31 := by
    change (popPair s (popPair s u 3) 2).pc + 4#64 = _
    rw [p2, site_succ]
  have p4 : (popFinal s (popThree s u)).pc = sitePC s.pc 32 := by
    change (popThree s u).pc + 4#64 = _
    rw [p3, site_succ]
  change ([⟨u.pc, some (u.sp + 48#64, 16), none, none⟩,
    ⟨(popPair s u 3).pc, some (u.sp + 32#64, 16), none, none⟩,
    ⟨(popPair s (popPair s u 3) 2).pc, some (u.sp + 16#64, 16), none, none⟩,
    ⟨(popThree s u).pc, some (u.sp, 16), none, none⟩,
    ⟨(popFinal s (popThree s u)).pc, none, none, none⟩] : List Observation) = _
  rw [pc, p1, p2, p3, p4, stack]
  rfl

end Discv5.ShellClose.ARM64.Windows
