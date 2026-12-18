import ImportedProofs.Discv5OnHandshake.RISCV64KeyStack
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.DeriveKeys.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open OnHandshake (Pointers KeyResult key_result keyBuffers derivation materialArea)
open OnHandshake.RISCV64 (AtChild Context key_arguments sitePC resumeSite)
open OnMessagePacket (challengeSlot resumeSP resume_call callSP)
open PacketEncode.RISCV64 (ramView fixedRegs)
open AES128GHASH.RV64 (octets)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure Derived (k : LinkLayout) (base : Address) (l : SendMessage.Layout) (q : Pointers)
    (i : OnHandshake.Input) (j : Nat) (p : Bucket.RISCV64.Placement)
    (s t : RegisterMachine) (log : Log) : Prop where
  model : ∃ c : Invocation k, c.world.entered = s ∧ inputs c.cpu = derivation i j ∧
    c.Scheduled (fun _ => none) 0 log.steps t ∧ c.Recorded (fun _ => none) 0 log.steps t log
  limit : log.steps ≤ RISCV64.limit
  pc : t.regs.get? .PC = some (sitePC base (resumeSite .derive))
  sp : t.regs.get? .x2 = some (resumeSP l)
  context : Context q t
  fixed : fixedRegs t = fixedRegs s
  system : SystemRegistersAgree s t
  result : ∃ code, t.regs.get? .x10 = some code ∧
    KeyResult l i j (ramView p s) (ramView p t) code

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {w : World} {p : Bucket.RISCV64.Placement} {place : Copy.RISCV64.Placement}
  {k : LinkLayout} {i : OnHandshake.Input}

theorem KeyHost.byte (host : KeyHost k w p place l) (t : RegisterMachine) (a : Address) :
    w.byte t a = (ramView p t).read8 a := by
  rw [World.byte,host.backing]; rfl

private theorem read1 (s : RegisterMachine) : readGpr s 1 = s.regs.get? .x1 := by
  change (s.regs.get? .x1).map id = _
  rw [Option.map_id]; rfl

private theorem read2 (s : RegisterMachine) : readGpr s 2 = s.regs.get? .x2 := by
  change (s.regs.get? .x2).map id = _
  rw [Option.map_id]; rfl

private theorem read3 (s : RegisterMachine) : readGpr s 3 = s.regs.get? .x3 := by
  change (s.regs.get? .x3).map id = _
  rw [Option.map_id]; rfl

private theorem read4 (s : RegisterMachine) : readGpr s 4 = s.regs.get? .x4 := by
  change (s.regs.get? .x4).map id = _
  rw [Option.map_id]; rfl

private theorem read9 (s : RegisterMachine) : readGpr s 9 = s.regs.get? .x9 := by
  change (s.regs.get? .x9).map id = _
  rw [Option.map_id]; rfl

private theorem read10 (s : RegisterMachine) : readGpr s 10 = s.regs.get? .x10 := by
  change (s.regs.get? .x10).map id = _
  rw [Option.map_id]; rfl

private theorem read18 (s : RegisterMachine) : readGpr s 18 = s.regs.get? .x18 := by
  change (s.regs.get? .x18).map id = _
  rw [Option.map_id]; rfl

private theorem read19 (s : RegisterMachine) : readGpr s 19 = s.regs.get? .x19 := by
  change (s.regs.get? .x19).map id = _
  rw [Option.map_id]; rfl

private theorem read20 (s : RegisterMachine) : readGpr s 20 = s.regs.get? .x20 := by
  change (s.regs.get? .x20).map id = _
  rw [Option.map_id]; rfl

private theorem read21 (s : RegisterMachine) : readGpr s 21 = s.regs.get? .x21 := by
  change (s.regs.get? .x21).map id = _
  rw [Option.map_id]; rfl

private theorem read26 (s : RegisterMachine) : readGpr s 26 = s.regs.get? .x26 := by
  change (s.regs.get? .x26).map id = _
  rw [Option.map_id]; rfl

theorem derive (v : l.Valid d) (arch : l.isa = .riscv64) (bound : j < 32)
    (call : AtChild base l q .derive w.entered)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k w p place l)
    (even : sitePC base (resumeSite .derive) &&& ~~~(1#64) = sitePC base (resumeSite .derive))
    (data : (keyBuffers l j).input (ramView p w.entered) = derivation i j) :
    ∃ t log, Derived k base l q i j p w.entered t log := by
  let c := keyInvocation v bound call work state slot host even
  have eq : c.world = w := rfl
  have cpu : c.cpu = w.initial := rfl
  have input := key_input v bound call work state slot host data
  have args := key_arguments call work state slot w.entry.regs
  have proof := requirements_iff.mp _root_.RISCV64.discv5_derive_keys.equal k
  obtain ⟨⟨n,t,run⟩,boundSteps⟩ := proof.termination c (fun _ => none) 0
  obtain ⟨sys,regs⟩ := proof.abi _ _ _ _ _ run
  obtain ⟨code,success⟩ := proof.reference _ _ _ _ _ run
  obtain ⟨failed,_⟩ := proof.disclosure _ _ _ _ _ run
  obtain ⟨_,rest,log,recorded,_⟩ := proof.memorySafety _ _ _ _ _ run
  have steps := recorded.2.1
  subst n
  have link := w.entry.regs.gprs 1
  rw [read1,call.link] at link
  have sp := w.entry.regs.gprs 2
  rw [read2,call.sp] at sp
  have ptr := (Option.some.inj sp).symm
  rw [eq] at regs
  rw [read10,cpu,input] at code
  have out : c.keys t = octets (ramView p t) (materialArea l).base 32 := by
    unfold Invocation.keys octets
    rw [cpu,args,eq]
    apply List.map_congr_left
    intro a _
    rw [host.byte]
    rfl
  rw [out,cpu,input] at success
  rw [cpu,input,eq,args] at failed
  rw [cpu,eq,args] at rest
  refine ⟨t,log,⟨c,rfl,input,run,recorded⟩,boundSteps _ _ run,run.2.trans link.symm,?_,
    ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,Prod.ext ?_ ?_,sys,_,code,key_result v bound rfl success ?_ ?_⟩
  · have h := regs 2 (by decide)
    rw [read2,read2,call.sp] at h
    rw [h,(resume_call (l := l) (by rw [arch]; decide)).1]
  · have h := regs 26 (by decide)
    rw [read26,read26] at h
    exact h.trans call.args.1.work
  · have h := regs 19 (by decide)
    rw [read19,read19] at h
    exact h.trans call.args.1.state
  · have h := regs 9 (by decide)
    rw [read9,read9] at h
    exact h.trans call.args.1.slot
  · have h := regs 18 (by decide)
    rw [read18,read18] at h
    exact h.trans call.args.1.key
  · have h := regs 21 (by decide)
    rw [read21,read21] at h
    exact h.trans call.args.1.flag
  · have h := regs 20 (by decide)
    rw [read20,read20] at h
    exact h.trans call.args.1.sender
  · have h := regs 3 (by decide)
    rw [read3,read3] at h
    exact h
  · have h := regs 4 (by decide)
    rw [read4,read4] at h
    exact h
  · intro bad a h
    rw [← host.byte,← host.byte]
    exact failed bad a h
  · intro a keep away
    rw [← host.byte,← host.byte]
    exact rest a (host.observed a keep) (held_outside v ptr keep) away

end Discv5.DeriveKeys.RISCV64
