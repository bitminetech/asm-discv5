import ImportedProofs.Secp256k1Sign.RecordResumeHashRISCV64
import ImportedProofs.Secp256k1Sign.EffectsRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (EntrySailText)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope linkedText destination instructionBudget)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects SamePermission PeerLocalPath)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.IDSign.RISCV64 (Nested Loan Preserved)
open Discv5.IDSign.RISCV64.Linux (Context Live LinuxText Trace)
set_option maxRecDepth 46000
set_option maxHeartbeats 3600000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {plan : Policy layout p} {tick : Nat} {before : Arm64.Memory}
  {scope : BorrowScope} {c : Nested (linkedAddress l + relative l .sign)}
  {schedule : MemorySchedule scope.protected}

theorem Issued.dispatch (h : Issued l state work x sk before s c)
    (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (plan : Policy layout p) (tick : Nat) :
    ∃ child, Dispatch layout p l .sign plan tick s (slice l 51 3) m child ∧
      Ready layout p l initial entered c.cpu child := by
  have basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl
  have mem : (execute signArgs s).mem = s.mem := by
    simp (config := {decide := true}) [execute,signArgs,basic_step,Instruction.step,CPU.advance,CPU.put]
  rw [h.call]
  exact a.dispatch os h.path mem h.site plan tick

theorem SignImages.live {base : Addr} (assets : SignImages base s)
    (digest : EntrySailText (base + destination .mac) s)
    (immutable : ∀ q, linkedText base q → ((s.mem.perm q).w && !(s.mem.perm q).x) = false) :
    Live base s := by
  refine ⟨assets.loaded,?_,digest,immutable⟩
  intro j active
  exact (assets.scalar s (fun _ _ => rfl)).code j (by obtain ⟨b,h⟩ := active;rw [h];simp)

theorem SignPosition.text {base : Addr} (pos : SignPosition state work s)
    (room : SignSpace state work 2224) (apart : TextApart l work)
    (q : Addr) (text : remainingText l q) : ¬(borrowScope base s).exclusive q := by
  rintro (lower | result)
  · rw [pos.private_window] at lower
    exact apart.lower q text (regionSlice_inside _ _ _ room.valid (by change 0+2112 ≤ 2224;decide) _ lower)
  · rw [pos.output_eq] at result
    exact apart.upper q text (room.result_inside _ result)

theorem Issued.position (h : Issued l state work x sk before s c) :
    SignPosition state work c.cpu :=
  ⟨h.key,h.hash,h.dst,by rw [← h.stack];bv_omega⟩

theorem Issued.ready (h : Issued l state work x sk before s c)
    (start : Ready layout p l initial entered c.cpu m)
    (os : LoopPlatform layout p l state work initial entered) (room : SignSpace state work 2224)
    (apart : TextApart l work) (held : ∀ q, remainingText l q → scope.protected q)
    (kept : Preserved c scope t) (view : VirtualState layout u t)
    (sys : SystemRegistersAgree m u) (ram : Discv5.RISCV64.LinuxRAM.RAMFrame p.ordinary m u)
    (perms : SamePermission initial t) :
    Ready layout p l initial entered t u := by
  apply start.text os view sys ram (fun q => (start.perms q).symm.trans (perms q))
  exact fun q hit => Crypto.ARM64.Imported.read8_of_cell _
    (kept q (held q hit) (h.position.text room apart q hit))

end Discv5.RecordBuild.RISCV64
