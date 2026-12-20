import ImportedProofs.Secp256k1Sign.RecordRegistersRISCV64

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

private theorem basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

private theorem diff_step (s : CPU) :
    Crypto.AES128CTR.RISCV64.Op.step (.core (.core (.core (.sub 11 10 5)))) s =
      (s.advance 4).put 11 (s.reg 10 - s.reg 5) := rfl

theorem InPlace.opened (l : LinkLayout) (s : CPU) : InPlace s (sequenceCPU l s) := by
  constructor <;> simp (config := {decide := true}) [sequenceCPU,entryState,openedState,afterLui,prefixOps,
    savedRegs,Instruction.step,CPU.advance,CPU.reg,CPU.put,CPU.write]

theorem EncodedSequence.registers {trace : List RLPUInt.RISCV64.Access}
    (h : EncodedSequence (storeLayout p) l x m n trace) (pre : VirtualState layout m s)
    (post : VirtualState layout n t) : InPlace s (execute begins t) := by
  have kept := h.restored.2.2.2.protectedRegisters
  have first : InPlace s t := InPlace.lift (ram := p.ordinary) (peers := []) (layout := layout)
    (n := n) pre.regs post.regs (kept _ rfl) (kept _ rfl) (kept _ rfl) (kept _ rfl)
  apply first.trans
  constructor <;> simp (config := {decide := true}) [execute,begins,starter,basic_step,Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem ListRun.registers (h : ListRun layout p l state work kind x s m plan tick n t xs) :
    InPlace s t := by
  have start : InPlace s (listCall l kind s) := by
    cases kind <;> constructor <;> simp (config := {decide := true}) [listCall,entryState,listReady,listArgs,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
  have kept := h.done.restored.2.2.2.protectedRegisters
  exact start.trans (InPlace.lift h.startView.regs h.view.regs
    (kept _ rfl) (kept _ rfl) (kept _ rfl) (kept _ rfl))

theorem Transfer.registers {base : Addr} (h : Transfer layout p base m n a b events plan tick)
    (pre : VirtualState layout m s) (post : VirtualState layout (resumeAt plan tick events n) t) :
    InPlace s t := by
  have kept := h.kept.protectedRegisters
  exact InPlace.lift pre.regs post.regs (kept _ rfl) (kept _ rfl) (kept _ rfl) (kept _ rfl)

theorem AppendRun.registers (h : AppendRun layout p l state work kind x b s m plan tick n t events) :
    InPlace s t := by
  have start : InPlace s (bodyCall l kind s) := by
    constructor <;> simp (config := {decide := true}) [bodyCall,entryState,bodyReady,bodyArgs,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
  exact start.trans (h.transfer.registers h.startView h.view)

theorem HashRun.registers {trace} (h : HashRun layout p l state work x s m plan tick n t trace) :
    InPlace s t := by
  have start : InPlace s (digestCall l s) := by
    simp only [digestCall,execute,digestArgs,List.foldl_cons,List.foldl_nil,basic_step,diff_step]
    constructor <;> simp (config := {decide := true}) [entryState,Instruction.step,CPU.reg,CPU.put,CPU.advance]
  exact start.trans h.regs

theorem Issued.registers {c : IDSign.RISCV64.Nested (linkedAddress l + relative l .sign)}
    (h : Issued l state work x sk a s c)
    (post : Crypto.Secp256k1.Sign.RISCV64.Published (linkedAddress l + relative l .sign) c.cpu t) :
    InPlace s t := by
  have start : InPlace s c.cpu := by
    rw [h.call]
    constructor <;> simp (config := {decide := true}) [signCall,entryState,execute,signArgs,basic_step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
  exact start.trans ⟨post.platform 3 (.inl rfl),post.platform 4 (.inr rfl),post.saved 9,post.saved 10⟩

theorem Sealed.registers (h : Sealed layout p l state work x sk a sig s m plan tick n t ys) :
    InPlace s t := by
  have start : InPlace s (signatureCall l s) := by
    constructor <;> simp (config := {decide := true}) [signatureCall,entryState,execute,signatureArgs,
      basic_step,Instruction.step,CPU.reg,CPU.put,CPU.advance]
  have kept := h.called.done.restored.2.2.2.protectedRegisters
  exact start.trans (InPlace.lift h.called.startView.regs h.called.view.regs
    (kept _ rfl) (kept _ rfl) (kept _ rfl) (kept _ rfl))

theorem Produced.registers (h : Produced layout p l state work x sk a sig initial entered plan tick s m t n xs ys events) :
    InPlace s t := by
  cases h with
  | run _ header _ encoded _ copy _ _ _ _ _ _ =>
    exact header.registers.trans (encoded.registers.trans copy.registers)

end Discv5.RecordBuild.RISCV64
