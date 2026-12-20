import ImportedProofs.Secp256k1Sign.RecordCallRegistersRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState applyHistory applyHistory_regs PeerWrite)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {s t u initial : CPU} {entered m n k : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
    {i tick : Nat} {e : EntrySet.Entry} {part : Part} {plan : Policy layout p}

variable {kind : Envelope} {sig : ByteArray} {a : Arm64.Memory}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {events : List Copy.RISCV64.Access} {b : Bytes}

theorem InPlace.payload_guard (s : CPU) : InPlace s (execute payloadGuard s) := by
  let a := (s.advance 4).put 5 (s.reg 2 + 112)
  let b := (a.advance 4).put 18 (a.reg 10 - a.reg 5)
  let c := (b.advance 2).put 10 (b.reg 0 + 4)
  let q := (c.advance 4).put 17 (c.reg 0 + 233)
  have run : execute payloadGuard s =
      if Branch.taken .ltu (q.reg 17) (q.reg 18) then
        {q with pc := q.pc + 142} else q.advance 4 := rfl
  rw [run]
  split <;> constructor <;> simp (config := {decide := true}) [q,c,b,a,CPU.reg,CPU.put,CPU.advance]

theorem InPlace.record_guard (s : CPU) : InPlace s (execute recordGuard s) := by
  let a := (s.advance 4).put 5 (s.reg 2 + 1920)
  let b := (a.advance 4).put 12 (a.reg 10 - a.reg 5)
  let c := (b.advance 2).put 10 (b.reg 0 + 4)
  let q := (c.advance 4).put 17 (c.reg 0 + 300)
  have run : execute recordGuard s =
      if Branch.taken .ltu (q.reg 17) (q.reg 12) then
        {q with pc := q.pc + 20} else q.advance 4 := rfl
  rw [run]
  split <;> constructor <;> simp (config := {decide := true}) [q,c,b,a,CPU.reg,CPU.put,CPU.advance]

open Discv5.IDSign.RISCV64 (loadFour skipInvalid invalid translate)

theorem InPlace.status (s : CPU) : InPlace s (afterSign s) := by
  have saved : InPlace s (translate s) := by
    unfold translate
    split <;> constructor <;> simp (config := {decide := true}) [invalid,skipInvalid,loadFour,Instruction.step,
      CPU.reg,CPU.put,CPU.advance,Branch.taken] <;> split <;> simp
  have run : afterSign s =
      if (translate s).reg 10 = 0 then (translate s).advance 2 else (translate s).advance 72 := by
    simp [afterSign,stopOnError,Instruction.step,Branch.taken]
    rfl
  rw [run]
  split <;> exact saved.trans ⟨rfl,rfl,rfl,rfl⟩

private theorem basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

theorem InPlace.publish (l : LinkLayout) (s : CPU) : InPlace s (publishing l s) := by
  constructor <;> simp (config := {decide := true}) [publishing,entryState,execute,publishArgs,
    basic_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,CPU.write]

theorem InPlace.success (s : CPU) : InPlace s (execute successOps s) := by
  constructor <;> simp (config := {decide := true}) [execute,successOps,basic_step,Instruction.step,
    CPU.advance,CPU.reg,CPU.put]

theorem Publication.registers
    (h : Publication layout p l state work x sig plan tick s m t n events) : InPlace s t := by
  cases h with
  | reject => exact InPlace.record_guard s
  | release _ _ _ entry view _ copy post _ _ _ _ _ eq =>
    rw [eq]
    have step := copy.registers view post
    rw [entry] at step
    exact (InPlace.record_guard s).trans ((InPlace.publish _ _).trans (step.trans (InPlace.success _)))

theorem Enclosed.registers {v w r}
    (h : Enclosed layout p l state work x sk initial entered plan tick s m n k t xs v w r events) :
    InPlace s r := h.header.registers.trans h.body.registers

end Discv5.RecordBuild.RISCV64
