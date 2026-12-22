import ImportedProofs.Secp256k1Sign.StepFieldFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


theorem endpoint_fragment (l : LinkLayout) (s : Cpu) (base : Word) (pc : s.rip = base+294)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (port : canonical (base+314) = true) :
    Fragment l base s (endpointPath (s.mem.readSize .q (position s+24)) (s.mem.readSize .q (position s+16))) := by
  have m : Matches l guardSites := guards_decoded l
  have first := Fragment.atOffset (base := base) 294 endpointV4 (m.slice 17 _ _ rfl)
    (by decide +kernel) pc
  have finish (t : Cpu) (atPort : t.rip = base+314) (k : Guarded s t) :
      Fragment l base t (portPath (s.mem.readSize .q (position s+16))) := by
    have h := port_fragment l t base atPort k.live bad
    rw [k.memory,k.position] at h
    exact h
  obtain ⟨a,f,g⟩ := endpointV4_effect s base pc live port
  unfold endpointPath
  split
  next four =>
    rw [if_pos four] at a
    exact first.append (finish _ a g)
  next four =>
    rw [if_neg four] at a
    have second := first.extend 304 endpointV6 (m.slice 20 _ _ rfl) (by decide +kernel) a
    obtain ⟨b,h⟩ := endpointV6_effect _ base a g.live bad
    rw [f] at b
    split
    · exact second
    next six =>
      rw [if_neg six] at b
      apply second.append
      rw [execute_append]
      exact finish _ b (g.trans h)

theorem fields_fragment (l : LinkLayout) (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (fieldOffset t))
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) :
    Fragment l base s (fieldPath (s.mem.readSize .q) (position s) s.regs.rdx t) := by
  have m : Matches l lengthSites := lengths_decoded l
  cases t with
  | datagram => exact packet_fragment l s base pc live bad ok
  | addNode => exact node_fragment l s base pc live bad
  | lookup => exact .atOffset 273 [finishSimple .lookup] (m.slice 12 _ _ rfl) (by decide +kernel) pc
  | opened => exact .atOffset 446 [finishSimple .opened] (m.slice 13 _ _ rfl) (by decide +kernel) pc
  | endpoint => exact endpoint_fragment l s base pc live bad port
  | entry => exact entry_fragment l s base pc live bad

theorem tagged_fragment (l : LinkLayout) (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) :
    Fragment l base s (taggedPath (s.mem.readSize .q) (position s) s.regs.rdx t) := by
  have m : Matches l lengthSites := lengths_decoded l
  have hit : Matches l (located (bodyOffset (some t)) (minimumCode t)) := by
    cases t with
    | datagram => exact m.slice 0 _ _ rfl
    | addNode => exact m.slice 2 _ _ rfl
    | lookup => exact m.slice 4 _ _ rfl
    | endpoint => exact m.slice 6 _ _ rfl
    | entry => exact m.slice 8 _ _ rfl
    | opened => exact m.slice 10 _ _ rfl
  have first := Fragment.atOffset (base := base) _ _ hit (by cases t <;> decide +kernel) pc
  obtain ⟨ip,r,on,df,mem⟩ := minimum_effect s base t pc live bad
  have g := Guarded.of_regs on df mem r
  unfold taggedPath
  split
  · exact first
  next small =>
    rw [if_neg small] at ip
    have h := fields_fragment l _ base t ip on bad ok port
    rw [g.memory,g.position,g.size] at h
    exact first.append h

end Discv5.Step.X86_64
