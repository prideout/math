import Saxton.Flags

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {A M : Type} [AddCommGroup M] (u : A → A)

def pull (f : List A → M) := fun l : List A => f (l.map u)

def prism (f : List A → M) : List A → M
  | [] => 0
  | a::l => f (a :: u a :: l.map u) - prism (fun s => f (a::s)) l

theorem cob_pull (f : List A → M) (l : List A) : cob (pull u f) l = cob f (l.map u) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [cob_cons,List.map_cons,cob_cons]
    exact congrArg (f (l.map u) - ·) (ih fun s => f (u a::s))

theorem prism_sub (f g : List A → M) (l : List A) :
    prism u (f-g) l = prism u f l - prism u g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons a l ih =>
    rw [prism,prism,prism]
    have he : (fun s => (f-g) (a::s)) = (fun s => f (a::s)) - (fun s => g (a::s)) := rfl
    rw [he,ih,Pi.sub_apply]; abel

theorem prism_boundary (f : List A → M) (l : List A) :
    cob (prism u f) l + prism u (cob f) l = f (l.map u) - f l := by
  induction l generalizing f with
  | nil => simp [prism]
  | cons a l ih =>
    rw [cob_cons,prism]
    let g : List A → M := fun t => f (a::t)
    have he : (fun t => prism u f (a::t)) =
        pull u (fun t => g (u a::t)) - prism u g := rfl
    have hd : (fun t => cob f (a::t)) = f - cob g := rfl
    rw [he,cob_sub,cob_pull,hd,prism_sub,cob_cons,cob_cons,List.map_cons]
    change _ - (_ - cob (prism u g) l) +
      (f _ - (g (l.map u) - _) - (_ - prism u (cob g) l)) = _ - g l
    rw [eq_sub_of_add_eq (ih g)];abel
end
end Saxton.Log
