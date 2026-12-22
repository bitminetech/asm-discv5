import ImportedProofs.Secp256k1Sign.LinuxMacStep
import ImportedProofs.Secp256k1Sign.LinuxSHA
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 300000
set_option maxHeartbeats 5200000

theorem resume_text {base : Addr} {s : CPU} {P : Addr → Prop}
    (h : EntrySailText base s) (p : (callerImage (shaAddress base)).Valid) (env : MemorySchedule P)
    (sha : ∀ q, (callerImage (shaAddress base)).Contains q → P q)
    (locals : ∀ q, hmacSailPaddedText base q → P q) (tick : Nat) :
    EntrySailText base (s.write (env.advance tick s)) := by
  have shaFits : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  have agrees (j : Nat) (hj : j < Crypto.RISCV64.image.size) :=
    env.preserves tick s _ (sha _ (caller_region_contains_offset (callerImage (shaAddress base)) p j hj))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (read8_of_cell _ (agrees j hj).symm).trans (h.shaLoaded j hj)
  · intro j hj
    have stable := agrees j hj
    change s.mem.cells (shaAddress base + BitVec.ofNat 64 j) =
      (env.advance tick s).cells (shaAddress base + BitVec.ofNat 64 j) at stable
    have previous := h.shaReadOnly j hj
    simp only [Arm64.Memory.perm] at previous
    simp only [memory_write, Arm64.Memory.perm, ← stable, previous]
  · exact ((canExec_cells_eq _ _ (shaAddress base) (codeEnd + 2) (fun j hj =>
      agrees j (Nat.lt_of_lt_of_le hj shaFits))).symm).trans h.shaExec
  · intro r family
    exact ((canExec_cells_eq _ _ _ _ (fun j hj =>
      env.preserves tick s _ (locals _ ⟨r, family, j, hj, rfl⟩))).symm).trans (h.localExec r family)
  · intro r family j
    have keep := env.preserves tick s _ (locals _ ⟨r, family, r.image.size + j.val,
      by have := j.isLt; omega, rfl⟩)
    exact (read8_of_cell _ keep.symm).trans (h.suffix r family j)


variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}

/-- Both local HMAC instructions and calls into the SHA image are observed
    on the same user machine, at the PC of the live fetch. -/
inductive MacRetired (base : Addr) (s : CPU) : List Access → CPU → instruction → Prop where
  | localOp {r : Crypto.HMACSHA256.Routine} {op : Crypto.HMACSHA256.RISCV64.Op} {ast}
      (member : r ∈ localBodies)
      (fetched : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width
        (routineAddress base r) s.pc s.mem.read8 = some op)
      (window : s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true)
      (decode : hmacInstruction (op.width,ast) = some op) :
      MacRetired base s (op.accesses s) (op.step s) ast
  | digest {i : Instruction} {ast}
      (fetch : fetched (shaAddress base) s = some i) (window : s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true)
      (decode : scalarOp ast = some i.op) :
      MacRetired base s (i.observations s) (i.step s) ast

attribute [local irreducible] Crypto.RISCV64.image Crypto.RISCV64.decodeAt
  Crypto.HMACSHA256.RISCV64.decodeAt Crypto.RISCV64.SailPort.stepScalar
  Crypto.HMACSHA256.RISCV64.entry Crypto.HMACSHA256.RISCV64.key Crypto.HMACSHA256.RISCV64.finish

private theorem local_retired {r : Crypto.HMACSHA256.Routine} {op : Crypto.HMACSHA256.RISCV64.Op} {s : CPU} {m : RegisterMachine}
    (member : r ∈ localBodies)
    (found : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width
      (routineAddress base r) s.pc s.mem.read8 = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) (code : EntrySailText base s)
    (hit : ∀ p n, Access.fetch p n ∈ op.accesses s → ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j))
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (later : ∀ w, UserDecodeProfile (setNextPC m (s.advance w).pc))
    (fetch : FetchAuthority layout m s)
    (data : ∀ w, VirtualData layout (setNextPC m (s.advance w).pc) s) :
    ∃ ast out, MacRetired base s (op.accesses s) (op.step s) ast ∧ stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have pc := hit s.pc op.width List.mem_cons_self 0 (fetched_positive found)
  have active : linkedCode base s.pc := by simpa using pc
  obtain ⟨ast,out,run,projection,after,system,frame,effects,window⟩ :=
    mac_step member found allowed active code.localExec view profile (later _) fetch (data _)
  have perm := List.all_eq_true.mp allowed (.fetch s.pc op.width) List.mem_cons_self
  simp only [Access.permitted,Bool.and_eq_true,beq_iff_eq] at perm
  exact ⟨ast,out,.localOp member found ⟨perm.1,window⟩ projection,run,after,system,frame,effects⟩

private theorem sha_case {returned : Bool} {s next : CPU} {event} {addr : Addr}
    (checked : checkedStep addr s = some (next,event,returned)) :
    ∃ i, fetched addr s = some i ∧ i.step s = next ∧ i.observations s = event ∧
      (i.observations s).all (Access.permitted s.mem) = true := by
  unfold checkedStep at checked
  split at checked
  · contradiction
  · rename_i i decoded
    dsimp only at checked
    split at checked
    · rename_i permit
      obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj (Option.some.inj checked) |>.imp_right Prod.mk.inj
      exact ⟨i,decoded,rfl,rfl,permit⟩
    · contradiction

private theorem digest_retired {returned : Bool} {s next : CPU} {event} {m : RegisterMachine}
    (step : checkedStep (shaAddress base) s = some (next,event,returned)) (code : EntrySailText base s)
    (fits : (callerImage (shaAddress base)).Valid) (aligned : (shaAddress base).toNat % 8 = 0)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (later : ∀ w, UserDecodeProfile (setNextPC m (s.advance w).pc))
    (fetch : FetchAuthority layout m s)
    (data : ∀ w, VirtualData layout (setNextPC m (s.advance w).pc) s) :
    ∃ ast out, MacRetired base s event next ast ∧ stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out next ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨i,parsed,rfl,rfl,rights⟩ := sha_case step
  have decoded := (fetch_loaded (shaAddress base) s code.shaLoaded).symm.trans parsed
  obtain ⟨ast,out,run,projection,after,system,frame,effects⟩ :=
    sha_retired (i := i) view profile (later i.bytes) fetch (data i.bytes) code.shaLoaded
      decoded fits aligned code.shaExec rights
  exact ⟨ast,out,MacRetired.digest parsed (pathFetchPermission decoded fits aligned code.shaExec) projection,run,after,system,frame,effects⟩

theorem mac_retired {s next : CPU} {event} {m : RegisterMachine}
    (step : ProgramStep base s event next) (code : EntrySailText base s)
    (fits : (callerImage (shaAddress base)).Valid) (aligned : (shaAddress base).toNat % 8 = 0)
    (hit : ∀ p n, Access.fetch p n ∈ event → ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j))
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (later : ∀ w, UserDecodeProfile (setNextPC m (s.advance w).pc))
    (fetch : FetchAuthority layout m s)
    (data : ∀ w, VirtualData layout (setNextPC m (s.advance w).pc) s) :
    ∃ ast out, MacRetired base s event next ast ∧ stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out next ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  cases step with
  | hmac member found allowed =>
    exact local_retired member found allowed code hit view profile later fetch data
  | sha checked => exact digest_retired checked code fits aligned view profile later fetch data

end Discv5.IDSign.RISCV64.Linux
