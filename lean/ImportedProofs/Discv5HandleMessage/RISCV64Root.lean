import ImportedProofs.Discv5HandleMessage.RISCV64Enter

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 450000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def rootTrace (base : Address) (l : Layout) :=
  tableBaseTrace base ++ ((rootOffsetTrace base (OnPong.header l) ++
    rootBaseTrace base) ++ (rootKindTrace base (row l 0) ++ scalarRootTrace base))

def rootState (base : Address) (l : Layout) (kind : Address) (s : Machine) :=
  let t := tableBaseState base l.scratch.base s
  let u := rootOffsetState base 24#64 t
  let v := rootBaseState base (OnPong.header l) 24#64 u
  let w := rootKindState base kind v
  scalarRootState base kind w

private theorem same_view (p : Placement) (s t : Machine) (eq : t.mem = s.mem) :
    view p t = view p s := by
  simp only [view,eq]

private theorem test_root {q kind : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg : s.regs.get? .x5 = some q)
    (record : ∀ t, Kept s t → t.mem = s.mem → WordRead p t q)
    (word : mappedBytes (view p s) q 8 = kind) :
    let u := scalarRootState base kind (rootKindState base kind s)
    BodyReplay base stop s (rootKindTrace base q ++ scalarRootTrace base) u ∧
    Kept s u ∧ u.regs.get? .PC = some (sitePC base (scalarRootTarget kind)) := by
  obtain ⟨d,kd⟩ := rootKind_run (word := kind) region pc arg
    (fun t k e => by rw [BitVec.add_zero]; exact record t k e)
    (by rw [BitVec.add_zero]; exact word)
  let w := rootKindState base kind s
  have regW : RegionReady p w base stop := fun z k e => region z (kd.trans k) e
  have value : w.regs.get? .x6 = some kind := advance_here _ _ _ _ (by decide)
  obtain ⟨f,kf⟩ := scalarRoot_run regW (read_put _ _ _) value
  exact ⟨d.append f,kd.trans kf,read_put _ _ _⟩

private theorem from_offset {b kind : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49)) (ptr : s.regs.get? .x5 = some b)
    (off : mappedBytes (view p s) (b + 8#64) 8 = 24#64)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (b + 8#64))
    (word : mappedBytes (view p s) (b + 24#64) 8 = kind)
    (record : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (b + 24#64)) :
    let u := rootOffsetState base 24#64 s
    let v := rootBaseState base b 24#64 u
    let w := scalarRootState base kind (rootKindState base kind v)
    BodyReplay base stop s ((rootOffsetTrace base b ++ rootBaseTrace base) ++
      (rootKindTrace base (b + 24#64) ++ scalarRootTrace base)) w ∧ Kept s w ∧
      w.regs.get? .PC = some (sitePC base (scalarRootTarget kind)) := by
  obtain ⟨one,kb⟩ := rootOffset_run region pc ptr read off
  let u := rootOffsetState base 24#64 s
  have regU : RegionReady p u base stop := fun w k e => region w (kb.trans k) e
  have arg : u.regs.get? .x5 = some b :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  have delta : u.regs.get? .x6 = some 24#64 := advance_here _ _ _ _ (by decide)
  obtain ⟨two,kc⟩ := rootBase_run regU (read_put _ _ _) arg delta
  let v := rootBaseState base b 24#64 u
  have loc : v.regs.get? .x5 = some (b + 24#64) := advance_here _ _ _ _ (by decide)
  have regV : RegionReady p v base stop := fun w k e => regU w (kc.trans k) e
  rw [← same_view p s v rfl] at word
  obtain ⟨three,kd,done⟩ := test_root regV (read_put _ _ _) loc
    (fun w k e => record w (kb.trans (kc.trans k)) e) word
  exact ⟨(one.append two).append three,kb.trans (kc.trans kd),done⟩

theorem root_run {kind : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (off : (ramView p s).read64 (OnPong.header l + 8#64) = 24#64)
    (word : (ramView p s).read64 (row l 0) = kind)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (OnPong.header l + 8#64))
    (record : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (row l 0)) :
    BodyReplay base stop s (rootTrace base l)
      (rootState base l kind s) ∧
    Kept s (rootState base l kind s) ∧
    (rootState base l kind s).regs.get? .PC = some (sitePC base (scalarRootTarget kind)) := by
  have atRow : OnPong.header l + 24#64 = row l 0 := by
    simp [row,Reference.MsgField.recordAddress]
  rw [view_word] at off word
  obtain ⟨a,ka⟩ := tableBase_run region pc work
  let t := tableBaseState base l.scratch.base s
  have regT : RegionReady p t base stop := fun w k e => region w (ka.trans k) e
  have ptr : t.regs.get? .x5 = some (OnPong.header l) := advance_here _ _ _ _ (by decide)
  rw [← same_view p s t rfl] at off word
  rw [← atRow] at word record
  obtain ⟨b,kb,done⟩ := from_offset regT (read_put _ _ _) ptr off
    (fun w k e => read w (ka.trans k) e) word (fun w k e => record w (ka.trans k) e)
  rw [atRow] at b
  exact ⟨a.append b,ka.trans kb,done⟩

end Discv5.HandleMessage.RISCV64
