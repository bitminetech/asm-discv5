import ImportedProofs.Secp256k1Sign.StepFieldFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


theorem endpoint_fragment (l : LinkLayout) (s : CPU) (base : Word) (pc : s.pc = base+218) :
    Fragment l base s (endpointPath (s.mem.read64 (s.reg 22+24)) (s.mem.read64 (s.reg 22+16))) := by
  have first := Fragment.atIndex (base := base) l 72 218 (endpointV4.map ordinary) rfl ⟨fun _ => rfl,⟨fun _ => rfl,trivial⟩⟩ pc
  have finish (t : CPU) (atPort : t.pc = base+234) (k : Guarded s t) :
      Fragment l base t (portPath (s.mem.read64 (s.reg 22+16))) := by
    have h := port_fragment l t base atPort
    rw [k.memory,k.position] at h
    exact h
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc
  unfold endpointPath
  split
  next four =>
    rw [if_pos four] at a
    exact first.append (finish _ a g)
  next four =>
    rw [if_neg four] at a
    have second := first.extend 75 228 (endpointV6.map ordinary) rfl ⟨fun _ => rfl,trivial⟩ a
    obtain ⟨b,h⟩ := endpointV6_effect _ base a
    rw [f] at b
    split
    · exact second
    next six =>
      rw [if_neg six] at b
      apply second.append
      rw [run_append]
      exact finish _ b (g.trans h)

theorem fields_fragment (l : LinkLayout) (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t)) :
    Fragment l base s (fieldPath s.mem.read64 (s.reg 22) (s.reg 6) t) := by
  cases t with
  | datagram => exact packet_fragment l s base pc
  | addNode => exact node_fragment l s base pc
  | lookup => exact .atIndex l 67 (fieldOffset .lookup) [ordinary (finishSimple .lookup)] rfl trivial pc
  | opened => exact .atIndex l 105 (fieldOffset .opened) [ordinary (finishSimple .opened)] rfl trivial pc
  | endpoint => exact endpoint_fragment l s base pc
  | entry => exact entry_fragment l s base pc

theorem tagged_fragment (l : LinkLayout) (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    Fragment l base s (taggedPath s.mem.read64 (s.reg 22) (s.reg 6) t) := by
  have first := Fragment.atIndex (base := base) l (tagIndex t+2) (bodyOffset (some t))
    ((minimumCode t).map ordinary) (by cases t <;> rfl) ⟨fun _ => rfl,trivial⟩ pc
  obtain ⟨ip,sz,status,k⟩ := minimum_effect s base t pc
  have g := Guarded.of_kept k sz status
  unfold taggedPath
  split
  · exact first
  next small =>
    rw [if_neg small] at ip
    have h := fields_fragment l _ base t ip
    rw [g.memory,g.position,g.size] at h
    exact first.append h

end Discv5.Step.RISCV64
