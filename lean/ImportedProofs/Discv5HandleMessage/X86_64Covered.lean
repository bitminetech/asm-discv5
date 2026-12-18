import ImportedProofs.Discv5HandleMessage.X86_64Shield
import ImportedProofs.Discv5HandleMessage.X86_64Resume

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 340000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t : Cpu}
  {dst src : Word} {n : Nat} {k : Site} {base : Address} {g : Copy.X86_64.Grants}

theorem transfer_frame {xs : List Copy.X86_64.Observation}
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (ranges : Ranges l dst src n)
    (away : ∀ j < 8, ¬code (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (path : Transferred g l code dst src n (moveCall base k s) t xs) :
    Shield code (byteView s.mem) (byteView t.mem) ∧ fixedRegs t = fixedRegs s := by
  have stable := Shield.transfer free ranges path.2.2.2.2.1
  have fixed := path.2.2.2.1.fixed
  have link := link_shield s.mem (s.regs.rsp-8#64) (sitePC base k) away
  exact ⟨link.trans stable,fixed⟩

private theorem body_fixed (s : Cpu) (pc1 pc2 pc3 v dx dy : Address) :
    let u := movePC s .r13 v pc1
    let w := movePC u .r12 (u.regs.r15 + dx) pc2
    let t := movePC w .rax (w.regs.rbp + dy) pc3
    fixedRegs t = fixedRegs s := rfl

private theorem add_rbx_fixed (s : Cpu) (pc off : Address) :
    fixedRegs (addRegister s .rbx off pc) = fixedRegs s := by
  simp only [fixedRegs,Crypto.X86_64.platformState,addRegister,Flags.add,Flags.fromResult]

private theorem test_fixed (s : Cpu) (pc n : Address) :
    fixedRegs {s with flags := Flags.sub .q n 2 s.flags, rip := pc} = fixedRegs s := by
  simp only [fixedRegs,Crypto.X86_64.platformState,Flags.sub,Flags.fromResult]

private theorem add_fixed (t : Cpu) (pc4 pc5 n off : Address) :
    let b := {t with flags := Flags.sub .q n 2 t.flags, rip := pc4}
    fixedRegs (addRegister b .rbx off pc5) = fixedRegs t := by
  exact (add_rbx_fixed _ pc5 off).trans (test_fixed t pc4 n)

private theorem offset_fixed (s : Cpu) (pc1 pc2 pc3 pc4 pc5 n delta off : Address) :
    let u := movePC s .r15 s.regs.rdi pc1
    let w := movePC u .rbx (u.regs.r15 + delta) pc2
    let t := movePC w .rbp n pc3
    let b := {t with flags := Flags.sub .q n 2 t.flags, rip := pc4}
    fixedRegs (addRegister b .rbx off pc5) = fixedRegs s := by
  let u := movePC s .r15 s.regs.rdi pc1
  let w := movePC u .rbx (u.regs.r15 + delta) pc2
  let t := movePC w .rbp n pc3
  have eq : fixedRegs t = fixedRegs s := rfl
  exact (add_fixed t pc4 pc5 n off).trans eq

private theorem begin_fixed (base : Address) (n offset : Nat) (tag : UInt8) (s : Cpu) :
    fixedRegs (beginState base (n+1) offset tag s) = fixedRegs s := by
  let v := BitVec.ofNat 64 (n+1)
  have a := offset_fixed s (sitePC base 8) (sitePC base 9) (sitePC base 10)
    (sitePC base (shortBodyTarget v)) (sitePC base 13) v 5472 (BitVec.ofNat 64 offset)
  have b := body_fixed (payloadBaseState base (BitVec.ofNat 64 offset) (headState base (n+1) s))
    (sitePC base 14) (sitePC base 15) (sitePC base 16) (tag.toBitVec.zeroExtend 64) 9384 (-1)
  exact b.trans a

private theorem fill_fixed (s : Cpu) (pc1 pc2 pc3 dx dy dz : Address) :
    let u := movePC s .rdi (s.regs.r12 + dx) pc1
    let w := movePC u .rsi (u.regs.rbx + dy) pc2
    let t := movePC w .rdx (w.regs.rbp + dz) pc3
    fixedRegs t = fixedRegs s := rfl

private theorem id_fixed (s : Cpu) (pc1 pc2 pc3 pc4 off dx dy : Address) :
    let u := movePC s .rdi (s.regs.r15 + dx) pc1
    let w := movePC u .rsi off pc2
    let z := movePC w .rsi (w.regs.r15 + w.regs.rsi + dy) pc3
    let t := movePC z .rdx z.regs.rbp pc4
    fixedRegs t = fixedRegs s := rfl

private theorem stages_fixed (base dst : Address) (s : Cpu) :
    fixedRegs (fillState base dst s) = fixedRegs s := by
  let v := bodyOffsetState base (dst+8#64)
    (bodyCapacityState base dst (bodyLengthState base (dst+16#64) s))
  have eq : fixedRegs v = fixedRegs s := rfl
  exact (fill_fixed v (sitePC base 20) (sitePC base 21) (sitePC base 22) 24 1 (-1)).trans eq

theorem body_frame_setup (body : ByteArray) (offset : Nat) (tag : UInt8)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q) :
    let b := beginState base (body.size+1) offset tag s
    let u := fillState base (encodedArea l).base b
    Shield code (byteView s.mem) (byteView u.mem) ∧ fixedRegs u = fixedRegs s := by
  let b := beginState base (body.size+1) offset tag s
  let u := fillState base (encodedArea l).base b
  have safe := fill_shield (base := base) v free b
  have same : b.mem = s.mem := (begin_args base body.size offset tag s).2.2.2
  have start : Shield code (byteView s.mem) (byteView b.mem) := by
    rw [same]
    exact ⟨fun _ _ => rfl⟩
  exact ⟨start.trans safe,(stages_fixed base _ b).trans (begin_fixed base body.size offset tag s)⟩

theorem id_frame_setup (q : Word)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q) :
    let b := blankState base l.scratch.base s
    let u := addressState base (OnPong.start (byteView s.mem) q) b
    Shield code (byteView s.mem) (byteView u.mem) ∧ fixedRegs u = fixedRegs s := by
  let b := blankState base l.scratch.base s
  let u := addressState base (OnPong.start (byteView s.mem) q) b
  have safe := blank_shield (base := base) v free s
  have eq := id_fixed b (sitePC base 47) (sitePC base 48)
    (sitePC base 49) (sitePC base 50) (OnPong.start (byteView s.mem) q) 64 9408
  have first : fixedRegs b = fixedRegs s := rfl
  exact ⟨safe,eq.trans first⟩

end Discv5.HandleMessage.X86_64
