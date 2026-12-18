import ImportedProofs.Discv5HKDFExtract.UserDecode.Step
import ImportedProofs.Discv5HKDFExtract.UserDecode.SHAStep
import ImportedProofs.Discv5ReseedRISCV64.Peer
import Proofs.HMACSHA256.RISCV64SailText

namespace Discv5.Imported.HKDFExtract.RISCV64.User
set_option maxRecDepth 8192
set_option maxHeartbeats 0

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (ProgramStep ScheduledExecution LinkedSailText KeepsLinkedText
  entry key finish routineAddress shaAddress localBodies linked_fetch_bytes)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def ExtractOnly (base : Addr) (event : List Access) : Prop :=
  ∀ pc width, Access.fetch pc width ∈ event →
    Crypto.HKDFSHA256.RISCV64.expand.image.size ≤
      (pc - routineAddress base Crypto.HKDFSHA256.RISCV64.expand).toNat

private theorem no_expand {base : Addr} {r : Routine} {s : CPU}
    {op : Crypto.HMACSHA256.RISCV64.Op} (linked : r ∈ localBodies)
    (fetched : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r)
      Crypto.HMACSHA256.RISCV64.Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (owned : ExtractOnly base (op.accesses s)) :
    Body r := by
  simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at linked
  rcases linked with rfl | rfl | rfl | rfl | rfl
  · exact .entry
  · exact .key
  · exact .finish
  · exact .extract
  · have inside : (s.pc - routineAddress base Crypto.HKDFSHA256.RISCV64.expand).toNat <
      Crypto.HKDFSHA256.RISCV64.expand.image.size := by
      by_contra outside
      unfold Routine.fetch at fetched
      simp only [guard, if_neg outside, Bind.bind, Option.bind] at fetched
      contradiction
    exact False.elim (Nat.not_lt_of_ge (owned _ _ (List.mem_cons_self ..)) inside)

def InSHAImage (base p : Addr) : Prop := ∃ j < image.size, p = shaAddress base + BitVec.ofNat 64 j

structure SHAText (base : Addr) (s : CPU) : Prop where
  loaded : ImageLoaded (shaAddress base) s.mem
  readOnly : ImageReadOnly (shaAddress base) s.mem
  executable : s.mem.canExec (shaAddress base) (codeEnd + 2) = true

private theorem SHAText.resume {base : Addr} {s : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    (h : SHAText base s) (insideScope : ∀ p, InSHAImage base p → P p) (tick : Nat) :
    SHAText base (s.write (env.advance tick s)) := by
  have shaCell (i : Nat) (inside : i < image.size) :=
    (env.preserves tick s _ (insideScope _ ⟨i, inside, rfl⟩)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i inside
    exact (read8_of_cell _ (shaCell i inside)).trans (h.loaded i inside)
  · intro i inside
    have before := h.readOnly i inside
    simp only [Arm64.Memory.perm] at before
    simp only [memory_write, Arm64.Memory.perm, shaCell i inside, before]
  · have pad : codeEnd + 2 ≤ image.size := by decide +kernel
    have same := Crypto.ARM64.Imported.canExec_cells_eq _ _ (shaAddress base) (codeEnd + 2)
      (fun i inside => shaCell i (by omega))
    exact same.trans h.executable

private theorem SHAText.after {base : Addr} {s out : CPU} {ev : List Access}
    (h : SHAText base s) (step : ProgramStep base s ev out) : SHAText base out := by
  refine ⟨?_, ?_, ?_⟩
  · intro i inside
    exact (read8_of_cell _ (step.protected _ (h.readOnly i inside))).trans (h.loaded i inside)
  · intro i inside
    change ((out.mem.perm (shaAddress base + BitVec.ofNat 64 i)).w &&
      !(out.mem.perm (shaAddress base + BitVec.ofNat 64 i)).x) = false
    rw [step.perm]
    exact h.readOnly i inside
  · exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm step.perm _ _ _).trans h.executable

def LocalTextAuthority (base : Addr) (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop :=
  ∀ {r : Routine} {op : Crypto.HMACSHA256.RISCV64.Op}, Body r →
    r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width
      (routineAddress base r) s.pc s.mem.read8 = some op →
    LocalFetch layout m s

private theorem user_step {base : Addr} {s out : CPU} {event : List Access}
    (step : ProgramStep base s event out) (onlyExtract : ExtractOnly base event)
    {layout : TranslatedMemory} {m : RegisterMachine}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : ∀ width, UserDecodeProfile (setNextPC m (s.advance width).pc))
    (fetch : FetchAuthority layout m s) (localFetch : LocalTextAuthority base layout m s)
    (data : ∀ width, VirtualData layout (setNextPC m (s.advance width).pc) s)
    (text : SHAText base s) (shaFits : (shaAddress base).toNat + image.size ≤ 2^64)
    (shaAlign : (shaAddress base).toNat % 8 = 0) :
    ∃ ast final, stepScalar.run m = .ok (some ast) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame layout.owned m final ∧ NativeEffects m final := by
  cases step with
  | @hmac r s op linked fetched allowed =>
    have body := no_expand linked fetched onlyExtract
    exact local_step body fetched allowed view profile (nextProfile _) (localFetch body fetched) (data _)
  | sha checked =>
    exact sha_step view profile nextProfile fetch data text.loaded shaFits shaAlign text.executable checked

/-- A physical peer step followed by one real User instruction. The logical
instruction and its event are related at the pre-retirement virtual view. -/
inductive UserTrace (base : Addr) (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → CPU → List (Option (PeerWrite layout ordinary)) → List (List Access) →
    List instruction → RegisterMachine → CPU → Prop where
  | nil (m : RegisterMachine) (s : CPU) :
      UserTrace base layout ordinary m s [] [] [] m s
  | cons {m next final : RegisterMachine} {s resumed after out : CPU}
      {peer : Option (PeerWrite layout ordinary)} {peers}
      {event : List Access} {events : List (List Access)} {ast : instruction} {asts}
      (symbolic : ProgramStep base resumed event after)
      (pre : VirtualState layout (applyPeer m peer) resumed)
      (native : stepScalar.run (applyPeer m peer) = .ok (some ast) next)
      (effects : NativeEffects (applyPeer m peer) next)
      (tail : UserTrace base layout ordinary next after peers events asts final out) :
      UserTrace base layout ordinary m s (peer :: peers) (event :: events) (ast :: asts) final out

theorem replay_user {base : Addr} {P : Addr → Prop} {schedule : MemorySchedule P}
    {tick : Nat} {s out initial : CPU} {events : List (List Access)}
    (path : ScheduledExecution base schedule tick s events out)
    (onlyExtract : ∀ e ∈ events, ExtractOnly base e)
    (code : SHAText base s) (keeps : ∀ p, InSHAImage base p → P p)
    (shaFits : (shaAddress base).toNat + image.size ≤ 2^64)
    (shaAlign : (shaAddress base).toNat % 8 = 0)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (seen : ∀ a, layout.observed a → ∀ n q, (schedule.advance n q).cells a = q.mem.cells a)
    (localFetch : ∀ m s, SystemRegistersAgree entered m → SamePermission initial s →
      RAMFrame ordinary entered m → VirtualState layout m s → LocalTextAuthority base layout m s)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, UserTrace base layout ordinary m s peers events asts final out ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ SamePermission initial out := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _ _, view, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | @cons tick s next out event events step tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := s.write (schedule.advance tick s)
      let resumed := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have updated : VirtualState layout resumed c := by
        refine ⟨⟨projected.regs.pc, projected.regs.gprs⟩, ?_⟩
        intro a observed
        exact (projected.ram a observed).trans
          (read8_of_cell a (seen a observed tick s).symm)
      have cRights : SamePermission initial c := fun p => (rights p).trans (scheduleRights tick s p)
      have cCode : SHAText base c := code.resume keeps tick
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, retired, ran, nextView, nextSystem, nextFrame, effects⟩ :=
        user_step step (onlyExtract _ List.mem_cons_self) updated
          (platform.native resumed (system.trans stable))
          (fun _ => platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (localFetch resumed c (system.trans stable) cRights (metadata.trans kept) updated) data cCode shaFits shaAlign
      have ordinaryWrites := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial next := fun p => (cRights p).trans (step.perm p).symm
      have remainingTicks : remaining.length = events.length := by simpa using ticks
      obtain ⟨final, asts, run, finalView, endSystem, endFrame, endRights⟩ :=
        ih (fun e belongs => onlyExtract e (List.mem_cons_of_mem _ belongs)) (cCode.after step) nextView
          ((system.trans stable).trans nextSystem) nextRights
          ((metadata.trans kept).trans ordinaryWrites) remaining remainingTicks
      exact ⟨final, ast :: asts, .cons step updated ran effects run, finalView,
        (stable.trans nextSystem).trans endSystem, (kept.trans ordinaryWrites).trans endFrame, endRights⟩

end Discv5.Imported.HKDFExtract.RISCV64.User
